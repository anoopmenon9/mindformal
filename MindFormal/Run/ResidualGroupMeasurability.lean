import MindFormal.Run.ResidualGroup
import MindFormal.Run.PhysicalGroupMeasurability
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

omit [Fintype A] [Nonempty A] in
/-- Joint measurability is proved from physical primitives and the retained
pulse durations. Neither a solution nor an endogenous history is an input. -/
theorem residual_group_response_measurable [Finite A]
    (D : Ω → ResidualGroupData A H N n T Λ) (hH : 0 ≤ H)
    (d : (a : A) → MindDriftData (Fin (N a)) (n a) (T a) (Λ a))
    (hd : ∀ a, PhysicalCoefficientRegularity (d a))
    (hdata : ∀ ω a, ((D ω).equations.member a).data = d a)
    (pause : A × Bool → ℝ)
    (hpa : ∀ ω c, ((D ω).equations.member c.1).pause c.2 = pause c)
    (hs : ∀ a, Measurable (fun ω ↦ ((D ω).equations.member a).start.val))
    (hw : ∀ a, Measurable (fun ω ↦ ((D ω).equations.member a).driver))
    (hpulse : ∀ a, Measurable (fun ω ↦ (D ω).pulseRemaining a))
    (hu : ∀ a, Measurable
      (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × HorizonTime H ↦
        (D p.1.1).input p.1.2 a p.2)) :
    Measurable (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
      (D p.1).response p.2) := by
  let : Fintype A := Fintype.ofFinite A
  have hr (a : A) : Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        (D p.1).memberResponse p.2 a) := by
    have hqm : Measurable
        (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × ℝ ↦
          (D p.1.1).pulse p.1.2 a p.2) := by
      have hpaf (ω : Ω) : ((D ω).equations.member a).pause true = pause (a,true) :=
        hpa ω (a,true)
      simp only [ResidualGroupData.pulse, hpaf]
      exact (residualPulse_joint_measurable (pause (a,true))).comp
        (((hpulse a |>.comp measurable_fst.fst).prodMk
          (measurable_subtype_coe.comp
            ((measurable_pi_apply (a,true)).comp measurable_fst.snd))).prodMk measurable_snd)
    refine physicalFixedSolution_measurable_horizon
      (Ω := Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (d a) (hd a) hH
      (fun p t ↦ (D p.1).input p.2 a t) (fun p t ↦ (D p.1).pulse p.2 a t)
      (hu a) hqm ?_ ?_ (fun p t _ i ↦ residualPulse_binary _ _ _ t i)
      (fun p ↦ ((D p.1).equations.member a).start.val)
      (fun p ↦ ((D p.1).equations.member a).driver)
      (fun p ↦ (D p.1).memberResponse p.2 a)
      (hs a |>.comp measurable_fst) (hw a |>.comp measurable_fst) ?_
    · intro p
      obtain ⟨U, hU, hb⟩ := ((D p.1).equations.single p.2 a).world.bounded
        (p.2 (a,false)).val (p.2 (a,false)).property
      exact ⟨U, hU, fun t ht ↦ by
        simpa only [PhysicalWorld.input, max_eq_left ht.1] using hb t ht⟩
    · intro p t ht
      simpa only [PhysicalWorld.input, max_eq_left ht.1] using
        ((D p.1).equations.single p.2 a).world.nonnegative
          (p.2 (a,false)).val (p.2 (a,false)).property t ht
    · intro p
      simpa only [hdata] using residual_group_response_spec (D p.1) p.2 a
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact Measurable.of_eval (fun a ↦ ((ContinuousMap.measurable_eval t).comp (hr a)).subtype_mk)

omit [Fintype A] [Nonempty A] in
/-- Measurable current releases give measurable native future records,
including simultaneous hits, deferred searches and fixed score ties. -/
theorem residual_group_prescribed_records_measurable [Finite A]
    (D : Ω → ResidualGroupData A H N n T Λ) (hH : 0 ≤ H)
    (pause : A × Bool → ℝ) (hp : ∀ c, 0 < pause c)
    (guards scores : (c : A × Bool) →
      C(PhysicalState (N c.1) (n c.1) (T c.1) (Λ c.1), Fin (N c.1) → ℝ))
    (hpa : ∀ ω c, ((D ω).equations.member c.1).pause c.2 = pause c)
    (hg : ∀ ω c, ((D ω).equations.member c.1).guard c.2 = guards c)
    (hs : ∀ ω c, ((D ω).equations.member c.1).score c.2 = scores c)
    (hrelease : ∀ c, Measurable (fun ω ↦ (D ω).releaseRemaining c))
    (hresponse : Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        (D p.1).response p.2)) :
    ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c)) := by
  let : Fintype A := Fintype.ofFinite A
  intro c
  let g := fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
    ((D p.1).flow.guard c).comp ((D p.1).observed p.2)
  let reads : C((a : A) → PhysicalState (N a) (n a) (T a) (Λ a), Fin (N c.1) → ℝ) :=
    (scores c).comp ⟨fun z ↦ z c.1, continuous_apply c.1⟩
  let v := fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
    fun t : ℝ ↦ reads (((D p.1).response p.2).IccExtend hH t)
  have hgm : Measurable g := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    apply Measurable.of_eval
    intro i
    have hx := (measurable_pi_apply c.1).comp ((ContinuousMap.measurable_eval t).comp hresponse)
    have hr : Measurable
        (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
          ((D p.1).releaseRemaining c : ℝ)) :=
      measurable_coe_nnreal_real.comp ((hrelease c).comp measurable_fst)
    simpa only [g, ResidualGroupData.flow, ResidualGroupData.observed,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, hg, Function.comp_def, Pi.sub_apply] using
      (((measurable_pi_apply i).comp ((guards c).continuous.measurable.comp hx)).min
        (measurable_const.sub hr))
  have hvm : Measurable
      (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × ℝ ↦ v p.1 p.2) :=
    (native_read_extend_continuous hH reads).measurable.comp
      ((hresponse.comp measurable_fst).prodMk measurable_snd)
  let schedule p := nativeScheduleOfPaths (fun t ↦ (g p).IccExtend hH t) (v p)
    H (pause c) (hp c) (fun _ ↦ by fun_prop)
  have hm := native_history_measurable_of_schedule hH (hp c) g v hgm hvm schedule
  convert hm using 1
  funext p
  apply native_history_congr_data _ _ (hpa p.1 c)
  · rfl
  · funext t
    exact congrArg (fun q ↦ q (((D p.1).response p.2).IccExtend hH t c.1)) (hs p.1 c)

/-- The endogenous residual group is jointly measurable. The two supplied
measurability statements are discharged by the preceding primitive lemmas. -/
theorem residual_group_constructed_measurable
    (D : Ω → ResidualGroupData A H N n T Λ)
    (hresponse : Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        (D p.1).response p.2))
    (hrecords : ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c))) :
    Measurable (fun ω ↦ (D ω).history) ∧
      Measurable (fun ω ↦ (D ω).response (D ω).history) := by
  have hh := FiniteClocks.finite_chosen_history_measurable (fun ω ↦ (D ω).flow) hrecords
  exact ⟨hh, hresponse.comp (measurable_id.prodMk hh)⟩

end
end MindFormal
