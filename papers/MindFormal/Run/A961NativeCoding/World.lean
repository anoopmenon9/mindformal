/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A961NativeCoding.Experiment
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! The judgment world as the project's causal world: on any ground carrying a case and a command
known at time zero, the experiment's input is a causal receipt of the strict-past action history,
jointly and progressively measurable, bounded on every horizon, nonnegative and silent off the
sensed contents. -/

namespace MindFormal.A961NativeCoding
noncomputable section
open MeasureTheory Set GroupsWorld
open scoped NNReal

theorem measurableSet_hasAction {N : ℕ} :
    MeasurableSet {h : FiniteActionHistory (Fin N) | HasAction h} := by
  have : {h : FiniteActionHistory (Fin N) | HasAction h} =
      ⋃ k : ℕ, (fun h : FiniteActionHistory (Fin N) ↦ (h.val k).2) ⁻¹' Set.range Sum.inl := by
    ext h
    simp only [HasAction, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_range]
    refine exists_congr fun k ↦ ?_
    cases (h.val k).2 <;> simp
  rw [this]
  exact MeasurableSet.iUnion fun k ↦ ((measurable_snd.comp ((measurable_pi_apply k).comp
    measurable_subtype_coe)) measurableSet_range_inl)

/-- The judgment input as one jointly measurable function of case, command, time and the
strict-past history. -/
theorem measurable_judgmentInput {N : ℕ} (ι : Fin 3 → Fin N) (sensed : Finset (Fin N))
    (ℓ : ℝ) :
    Measurable fun p : (Bool × ℝ) × ℝ≥0 × FiniteActionHistory (Fin N) ↦
      judgmentInput ι sensed p.1.1 p.1.2 ℓ p.2.1 p.2.2 := by
  classical
  have ht : Measurable fun p : (Bool × ℝ) × ℝ≥0 × FiniteActionHistory (Fin N) ↦ (p.2.1 : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)
  have hcase : MeasurableSet {p : (Bool × ℝ) × ℝ≥0 × FiniteActionHistory (Fin N) | p.1.1 = true} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const
  have hact : MeasurableSet {p : (Bool × ℝ) × ℝ≥0 × FiniteActionHistory (Fin N) |
      HasAction p.2.2} := (measurable_snd.comp measurable_snd) measurableSet_hasAction
  refine Measurable.of_eval fun i ↦ ?_
  unfold judgmentInput
  refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
  refine Measurable.ite (MeasurableSet.const _) ?_ ?_
  · exact Measurable.ite (measurableSet_lt ht measurable_const)
      (measurable_const.add (Measurable.ite hcase measurable_const measurable_const))
      (measurable_snd.comp measurable_fst)
  · refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
    exact (measurable_const.add (Measurable.ite hact measurable_const measurable_const)).add
      (Measurable.ite (measurableSet_le measurable_const ht) measurable_const measurable_const)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {N : ℕ}

/-- **The judgment world** on a ground carrying a case and a command known at time zero, with a
nonnegative load: the experiment's input read from the strict-past action history. -/
def judgmentWorld (ι : Fin 3 → Fin N) (sensed : Finset (Fin N)) (case : Ω → Bool)
    (cmd : Ω → ℝ) (ℓ : ℝ) (hcase : Measurable[ℱ 0] case) (hcmd : Measurable[ℱ 0] cmd)
    (hcmd0 : ∀ ω, 0 ≤ cmd ω) (hℓ : 0 ≤ ℓ) :
    PrimitiveWorld (A := Unit) (N := fun _ ↦ N) μ ℱ (fun _ ↦ sensed) where
  emit t h ω _ i := judgmentInput ι sensed (case ω) (cmd ω) ℓ t (h ()) i
  joint := by
    have h1 : Measurable fun p : ℝ≥0 × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦ case p.2.2 :=
      (hcase.mono (ℱ.le 0) le_rfl).comp (measurable_snd.comp measurable_snd)
    have h2 : Measurable fun p : ℝ≥0 × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦ cmd p.2.2 :=
      (hcmd.mono (ℱ.le 0) le_rfl).comp (measurable_snd.comp measurable_snd)
    have h3 : Measurable fun p : ℝ≥0 × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦
        (p.2.1 ()).val :=
      measurable_subtype_coe.comp ((measurable_pi_apply ()).comp (measurable_fst.comp
        measurable_snd))
    have h4 : Measurable fun p : ℝ≥0 × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦
        actionPast (p.1 : ℝ) (p.2.1 ()).val :=
      actionPast_measurable.comp ((measurable_coe_nnreal_real.comp measurable_fst).prodMk h3)
    have hc : Measurable fun p : ℝ≥0 × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦
        ((case p.2.2, cmd p.2.2), p.1, actionPast (p.1 : ℝ) (p.2.1 ()).val) :=
      (h1.prodMk h2).prodMk (measurable_fst.prodMk h4)
    have hj := (measurable_judgmentInput ι sensed ℓ).comp hc
    exact Measurable.of_eval fun _ ↦ hj
  progressive t := by
    let : MeasurableSpace Ω := ℱ t
    have h1 : Measurable fun p : Iic t × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦ case p.2.2 :=
      (hcase.mono (ℱ.mono zero_le) le_rfl).comp (measurable_snd.comp measurable_snd)
    have h2 : Measurable fun p : Iic t × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦ cmd p.2.2 :=
      (hcmd.mono (ℱ.mono zero_le) le_rfl).comp (measurable_snd.comp measurable_snd)
    have h0 : Measurable fun p : Iic t × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦
        (p.1 : ℝ≥0) := measurable_subtype_coe.comp measurable_fst
    have h3 : Measurable fun p : Iic t × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦
        (p.2.1 ()).val :=
      measurable_subtype_coe.comp ((measurable_pi_apply ()).comp (measurable_fst.comp
        measurable_snd))
    have h4 : Measurable fun p : Iic t × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦
        actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 ()).val :=
      actionPast_measurable.comp ((measurable_coe_nnreal_real.comp h0).prodMk h3)
    have hc : Measurable fun p : Iic t × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦
        ((case p.2.2, cmd p.2.2), (p.1 : ℝ≥0), actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 ()).val) :=
      (h1.prodMk h2).prodMk (h0.prodMk h4)
    have hj := (measurable_judgmentInput ι sensed ℓ).comp hc
    exact Measurable.of_eval fun _ ↦ hj
  common_bound := Filter.Eventually.of_forall fun ω h H ↦ by
    refine ⟨3 + cmd ω + 2 + ℓ, by linarith [hcmd0 ω], fun t _ ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by linarith [hcmd0 ω])).mpr fun _ ↦
      (pi_norm_le_iff_of_nonneg (by linarith [hcmd0 ω])).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    unfold judgmentInput
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hcmd0 ω]
  nonnegative t h ω := by
    intro _ i
    change 0 ≤ judgmentInput ι sensed (case ω) (cmd ω) ℓ t _ i
    unfold judgmentInput
    split_ifs <;> linarith [hcmd0 ω]
  off_sensed t h ω _ i hi := by
    unfold judgmentInput
    exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hi

end
end MindFormal.A961NativeCoding
