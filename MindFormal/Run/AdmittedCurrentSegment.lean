import MindFormal.Run.CurrentSegmentLaw
import MindFormal.Run.GroupRestartKernel
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- Use an admitted family's actual coefficients, its own constant loading
matrices, original IV/V reads and joint fresh-source law in the residual
constructor. `advance` is the declared endpoint memory update, not a path,
kernel, invariance certificate or sufficient-state premise. The old world's
program is evaluated relative to this segment; its equality to the original
world after arbitrary encounters has NOT been established in this adapter. -/
def AdmittedGroup.currentSegment (E : AdmittedGroup Ω A N n T Λ J) (H : ℝ≥0)
    (advance : (E.world.Memory × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) → E.world.Memory)
    (ha : Measurable advance) :
    CurrentSegmentProgram A (H : ℝ) N n T Λ E.world.Memory
      (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) where
  horizon_nonneg := H.coe_nonneg
  data := E.data.data
  regular := E.data.regular
  rate_nonneg := E.data.rate_nonneg
  driver := fun w a ↦ ⟨fun t i ↦ ∑ j, (E.constant a).matrix i j *
    (w (.inl j) ⟨t, t.property.1⟩ - w (.inl j) 0), by fun_prop⟩
  driver_measurable := by
    intro a
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    apply Measurable.of_eval
    intro i
    apply Finset.measurable_sum
    intro j _
    exact (((ContinuousMap.measurable_eval (⟨t, t.property.1⟩ : ℝ≥0)).comp
      (measurable_pi_apply (Sum.inl j))).sub
        ((ContinuousMap.measurable_eval (0 : ℝ≥0)).comp
          (measurable_pi_apply (Sum.inl j)))).const_mul _
  driver_zero := by
    intro w a
    ext i
    change (∑ j, (E.constant a).matrix i j * (w (.inl j) 0 - w (.inl j) 0)) = 0
    simp
  driver_trace := by
    intro w a t i l
    have hz (j : J) : (E.constant a).matrix (.inr (.inr (.inr (i,l)))) j = 0 := by
      rw [← (E.constant a).constant (0,0,0)]
      exact (E.admission a).trace_noise_zero _ i l j
    simp [mindTrace, hz]
  pause := fun c ↦ (E.mind c.1).pause c.2
  pause_pos := fun c ↦ (E.admission c.1).pause_positive c.2
  guard := fun c ↦ ((E.mind c.1).reads.guards) c.2
  score := fun c ↦ ((E.mind c.1).reads.scores) c.2
  world := fun m w ↦ ((E.replayData
    (fun a ↦ (emptyCurrentMind (N a) (n a) (T a) (Λ a)).1, m, w)).toFinite H).world
  input_measurable := by
    intro a
    have ht : Measurable (fun p :
        ((E.world.Memory × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) ×
          FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × HorizonTime (H : ℝ) ↦
        (⟨p.2.val, p.2.property.1⟩ : ℝ≥0)) :=
      (measurable_subtype_coe.comp measurable_snd).subtype_mk
    exact (E.world.program_joint a).comp
      ((measurable_fst.fst.prodMk
        (Measurable.of_eval (fun b ↦
          (measurable_pi_apply (b,false)).comp measurable_fst.snd))).prodMk ht)
  nextMemory := advance
  nextMemory_measurable := ha

/-- The new segment transition is an inhabited Markov kernel on exactly
the current-coordinate space, for every admitted heterogeneous family. The
law is the family's constructed joint fresh law, including private sources.
This proves neither its original-encounter identification nor invariance. -/
theorem admitted_current_segment_kernel (E : AdmittedGroup Ω A N n T Λ J) (H : ℝ≥0)
    (advance : (E.world.Memory × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) → E.world.Memory)
    (ha : Measurable advance) :
    IsMarkovKernel ((E.currentSegment H advance ha).kernel E.freshLaw) := inferInstance

omit [Fintype A] [Nonempty A] in
/-- No inhabitant of the retained physical state space is postulated. -/
theorem admitted_current_state_nonempty (E : AdmittedGroup Ω A N n T Λ J) :
    Nonempty (CurrentGroupState A N n T Λ E.world.Memory) := by
  have := E.ground.probability
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure E.ground.μ
  exact ⟨(fun a ↦ emptyCurrentMind (N a) (n a) (T a) (Λ a), E.world.initial ω)⟩

end
end MindFormal
