import MindFormal.Run.GroupRecords
import MindFormal.Run.PhysicalSolverMeasurability
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

omit [Fintype A] [Nonempty A] in
/-- Joint measurability of the separate original-equation responses follows
from primitive starts, additive drivers, pauses and prescribed joint inputs.
The regular drift may differ between members but is fixed across realizations.
No solution or coupled-record measurability is assumed. -/
theorem physical_group_response_measurable [Finite A]
    (D : Ω → PhysicalGroupData A H N n T Λ) (hH : 0 ≤ H)
    (d : (a : A) → MindDriftData (Fin (N a)) (n a) (T a) (Λ a))
    (hd : ∀ a, PhysicalCoefficientRegularity (d a))
    (hdata : ∀ ω a, ((D ω).member a).data = d a)
    (hs : ∀ a, Measurable (fun ω ↦ ((D ω).member a).start.val))
    (hw : ∀ a, Measurable (fun ω ↦ ((D ω).member a).driver))
    (hp : ∀ a, Measurable (fun ω ↦ ((D ω).member a).pause true))
    (hu : ∀ a, Measurable
      (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × HorizonTime H ↦
        (D p.1.1).world.read p.2
          (fun b ↦ actionPast p.2 (p.1.2 (b, false)).val) a)) :
    Measurable (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
      (D p.1).response p.2) := by
  let : Fintype A := Fintype.ofFinite A
  have hr (a : A) : Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        ((D p.1).single p.2 a).response (fun c ↦ p.2 (a,c))) := by
    have hum : Measurable
        (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × HorizonTime H ↦
          ((D p.1.1).single p.1.2 a).world.input (p.1.2 (a,false)).val p.2) := by
      convert hu a using 1
      funext p
      rw [physical_group_input, max_eq_left p.2.property.1]
    have hqm : Measurable
        (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × ℝ ↦
          historyPulse (((D p.1.1).member a).pause true) (p.1.2 (a,true)).val p.2) := by
      exact historyPulse_joint_measurable.comp
        (((hp a |>.comp measurable_fst.fst).prodMk
          (measurable_subtype_coe.comp
            ((measurable_pi_apply (a,true)).comp measurable_fst.snd))).prodMk measurable_snd)
    refine physicalFixedSolution_measurable_horizon
      (Ω := Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (d a) (hd a) hH
      (fun p t ↦ ((D p.1).single p.2 a).world.input (p.2 (a,false)).val t)
      (fun p t ↦ historyPulse (((D p.1).member a).pause true) (p.2 (a,true)).val t)
      hum hqm ?_ ?_ (fun p t _ i ↦ historyPulse_binary _ _ t i)
      (fun p ↦ ((D p.1).member a).start.val)
      (fun p ↦ ((D p.1).member a).driver)
      (fun p ↦ ((D p.1).single p.2 a).response (fun c ↦ p.2 (a,c)))
      (hs a |>.comp measurable_fst) (hw a |>.comp measurable_fst) ?_
    · intro p
      obtain ⟨U, hU, hb⟩ := ((D p.1).single p.2 a).world.bounded
        (p.2 (a,false)).val (p.2 (a,false)).property
      exact ⟨U, hU, fun t ht ↦ by
        simpa only [PhysicalWorld.input, max_eq_left ht.1] using hb t ht⟩
    · intro p t ht
      simpa only [PhysicalWorld.input, max_eq_left ht.1] using
        ((D p.1).single p.2 a).world.nonnegative
          (p.2 (a,false)).val (p.2 (a,false)).property t ht
    · intro p
      simpa only [PhysicalGroupData.single, hdata] using
        physical_response_spec ((D p.1).single p.2 a) (fun c ↦ p.2 (a,c))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro a
  exact ((ContinuousMap.measurable_eval t).comp (hr a)).subtype_mk

omit [Fintype A] [Nonempty A] in
/-- The continuous original native reads turn measurable prescribed paths
into measurable records for every member and clock. Pauses and reads are
fixed across realizations, but each member keeps its own distinct values. -/
theorem physical_group_prescribed_records_measurable
    (D : Ω → PhysicalGroupData A H N n T Λ) (hH : 0 ≤ H)
    (pause : A × Bool → ℝ) (hp : ∀ c, 0 < pause c)
    (guards scores : (c : A × Bool) →
      C(PhysicalState (N c.1) (n c.1) (T c.1) (Λ c.1), Fin (N c.1) → ℝ))
    (hpa : ∀ ω c, ((D ω).member c.1).pause c.2 = pause c)
    (hg : ∀ ω c, ((D ω).member c.1).guard c.2 = guards c)
    (hs : ∀ ω c, ((D ω).member c.1).score c.2 = scores c)
    (hresponse : Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦ (D p.1).response p.2)) :
    ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c)) := by
  intro c
  let readg : C((a : A) → PhysicalState (N a) (n a) (T a) (Λ a), Fin (N c.1) → ℝ) :=
    (guards c).comp ⟨fun z ↦ z c.1, continuous_apply c.1⟩
  let reads : C((a : A) → PhysicalState (N a) (n a) (T a) (Λ a), Fin (N c.1) → ℝ) :=
    (scores c).comp ⟨fun z ↦ z c.1, continuous_apply c.1⟩
  let g := fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
    readg.comp ((D p.1).response p.2)
  let v := fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
    fun t : ℝ ↦ reads (((D p.1).response p.2).IccExtend hH t)
  have hgm : Measurable g :=
    (ContinuousMap.continuous_postcomp readg).measurable.comp hresponse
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
  · funext t
    exact congrArg (fun q ↦ q (((D p.1).response p.2).IccExtend hH t c.1)) (hg p.1 c)
  · funext t
    exact congrArg (fun q ↦ q (((D p.1).response p.2).IccExtend hH t c.1)) (hs p.1 c)

/-- Measurability of the actual assembled histories and each actual member
path. The two premises are proved from primitive data by the preceding
theorems; finite termination and measurable selection close the coupling. -/
theorem physical_group_constructed_measurable
    (D : Ω → PhysicalGroupData A H N n T Λ)
    (hresponse : Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦ (D p.1).response p.2))
    (hrecords : ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c))) :
    Measurable (fun ω ↦ (D ω).history) ∧ ∀ a, Measurable (fun ω ↦ (D ω).path a) := by
  refine ⟨FiniteClocks.finite_chosen_history_measurable (fun ω ↦ (D ω).flow) hrecords, ?_⟩
  have hp := FiniteClocks.finite_chosen_path_measurable (fun ω ↦ (D ω).flow) hrecords hresponse
  intro a
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply a).comp ((ContinuousMap.measurable_eval t).comp hp)

end
end MindFormal
