import MindFormal.Run.CurrentSegmentLaw
import MindFormal.Run.ResidualSearchShift
set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]

namespace CurrentSegmentProgram

/-- The actual computed future record through an in-segment cut, including
events at the cut. This is a read, not another retained coordinate. -/
def cutHistory (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (p : P.State × Source) (t : HorizonTime H) (c : A × Bool) :
    FiniteActionHistory (Fin (N c.1)) :=
  censorHistory (WithTop.some t.val.toNNReal)
    ((P.residual p).history c).val

/-- The closed native prefix is jointly measurable in state, source and cut. -/
theorem cutHistory_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (c : A × Bool) :
    Measurable (fun p : (P.State × Source) × HorizonTime H ↦ P.cutHistory p.1 p.2 c) := by
  have ht : Measurable (fun p : (P.State × Source) × HorizonTime H ↦
      p.2.val.toNNReal) :=
    (measurable_subtype_coe.comp measurable_snd).real_toNNReal
  exact measurable_censorHistory.comp (ht.withTop_coe.prodMk
    ((measurable_subtype_coe.comp ((measurable_pi_apply c).comp
      P.constructed_measurable.1)).comp measurable_fst))

/-- Every mind coordinate throughout the computed segment: full physical
arrays and the remaining durations read from the actual closed record.
World memory must come from its own evolution, not from the endpoint map. -/
def mindsAt (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (p : P.State × Source) (t : HorizonTime H) :
    (a : A) → CurrentMindState (N a) (n a) (T a) (Λ a) := fun a ↦
  ((P.residual p).path a t,
    RetainedClock.remainingPulse t (P.pause (a,true)) (p.1.1 a).2.1 (P.cutHistory p t (a,true)),
    fun c ↦ RetainedClock.remainingRelease t (P.pause (a,c)) ((p.1.1 a).2.2 c)
      (P.cutHistory p t (a,c)))

/-- Full mind reads are jointly measurable in entering state, own source
and time, including the endogenous clock and pulse jumps. -/
theorem mindsAt_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source) :
    Measurable (fun p : (P.State × Source) × HorizonTime H ↦ P.mindsAt p.1 p.2) := by
  have ht := measurable_subtype_coe.comp
    (measurable_snd : Measurable (Prod.snd : (P.State × Source) × HorizonTime H → _))
  have hx := continuous_eval.measurable.comp
    ((P.constructed_measurable.2.comp measurable_fst).prodMk measurable_snd)
  apply Measurable.of_eval
  intro a
  apply Measurable.prodMk ((measurable_pi_apply a).comp hx)
  apply Measurable.prodMk
  · exact (RetainedClock.remainingPulse_joint_measurable (P.pause (a,true))).comp
      ((ht.prodMk (((measurable_pi_apply a).comp measurable_fst.fst.fst).snd.fst)).prodMk
        (P.cutHistory_measurable (a,true)))
  · apply Measurable.of_eval
    intro c
    exact (RetainedClock.remainingRelease_joint_measurable (P.pause (a,c))).comp
      ((ht.prodMk ((measurable_pi_apply c).comp
        (((measurable_pi_apply a).comp measurable_fst.fst.fst).snd.snd))).prodMk
          (P.cutHistory_measurable (a,c)))

/-- At the horizon, the closed read is the entire computed native record. -/
theorem cutHistory_endpoint (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (p : P.State × Source) (c : A × Bool) :
    P.cutHistory p ⟨H, P.horizon_nonneg, le_rfl⟩ c = ((P.residual p).history c).val := by
  let S := (P.residual p).flow.schedule (P.residual p).history c
  have hh : ((P.residual p).history c).val = nativeActionHistory S :=
    (residual_group_solution (P.residual p)).2 c
  unfold cutHistory
  rw [hh]
  apply Subtype.ext
  funext k
  rw [censorHistory_val]
  cases he : (S.search k).event with
  | none => simp only [nativeActionHistory, he, ite_self]
  | some z =>
    have ht : z.1.toNNReal ≤ H.toNNReal :=
      Real.toNNReal_le_toNNReal ((S.search k).attained z.1 z.2 he).2.1
    simp only [nativeActionHistory, he, slotTime, WithTop.coe_le_coe, ht, ite_true]

/-- All mind coordinates at the horizon agree with the original segment
update, including unfinished entering and newly selected pulse/release work. -/
theorem mindsAt_endpoint (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (p : P.State × Source) :
    P.mindsAt p ⟨H, P.horizon_nonneg, le_rfl⟩ = (P.update p).1 := by
  funext a
  simp only [mindsAt, update, cutHistory_endpoint]

end CurrentSegmentProgram
end
end MindFormal
