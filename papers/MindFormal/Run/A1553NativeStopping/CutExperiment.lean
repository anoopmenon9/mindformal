/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.CutWindow
import MindFormal.Run.A1553NativeStopping.CutNormal
import MindFormal.Run.A1553NativeStopping.NativeStart
import MindFormal.Run.A699Shared.CutWorld

set_option linter.style.header false

/-! The elapsed experiment retains the complete original physical equation, both clocks and
the realized constant receipt. Its filtration contains the original stopped information. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
  A699Shared A1017BlankCoding A1067NativeFlowKernel
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))

theorem cut_null (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (S : Set Ω) (hS : μ S = 0) : MeasurableSet[cutFiltration hτ 0] S := by
  rw [cutFiltration_zero]
  have hle := (isStoppingTime_const F (0 : ℝ≥0)).measurableSpace_mono hτ
    (fun ω ↦ WithTop.coe_le_coe.mpr (show 0 ≤ τ ω from zero_le))
  rw [IsStoppingTime.measurableSpace_const] at hle
  exact hle _ (complete S hS)

/-- Passing to elapsed time at a finite cut preserves right-continuity. -/
instance cut_rightContinuous [F.IsRightContinuous] : (cutFiltration hτ).IsRightContinuous where
  RC s := by
    rw [Filtration.rightCont_eq]
    intro S hS
    change MeasurableSet[(cut_add_stopping hτ s).measurableSpace] S
    have hget (t : ℝ≥0) (ht : s < t) : MeasurableSet[(cut_add_stopping hτ t).measurableSpace] S :=
      (MeasurableSpace.measurableSet_iInf.mp
        (MeasurableSpace.measurableSet_iInf.mp hS t)) ht
    refine ⟨(hget (s + 1) (by simp)).1, fun a ↦ ?_⟩
    have hright : MeasurableSet[F.rightCont a] (S ∩ {ω | ((τ ω + s : ℝ≥0) : WithTop ℝ≥0) ≤ a}) := by
      rw [Filtration.rightCont_eq]
      simp only [MeasurableSpace.measurableSet_iInf]
      intro b hab
      let δ := b - a
      have hδ : 0 < δ := tsub_pos_of_lt hab
      have hp : s < s + δ := lt_add_of_pos_right s hδ
      have hb : a + δ = b := add_tsub_cancel_of_le hab.le
      convert (hget (s + δ) hp).2 b using 1
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe, ← add_assoc, ← hb,
        add_le_add_iff_right]
    exact Filtration.IsRightContinuous.RC a _ hright

section Constant
variable {N n p q m : ℕ} [IsProbabilityMeasure μ] {B : Fin m → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ F B} (E : NExp hB N n p q)
  (K : ℝ≥0) (hK : ∀ ω, τ ω ≤ K)
  (inp : Fin N) (command : Ω → unitInterval) (hz : Measurable[F 0] command)
  (hin : ∀ t ω, E.observed.input t ω () = choiceInput inp (E.observed.member ()).sensed (command ω))

include hz in
private theorem command_known_cut : Measurable[cutFiltration hτ 0] command := by
  rw [cutFiltration_zero]
  have hzle := (isStoppingTime_const F (0 : ℝ≥0)).measurableSpace_mono hτ
    (fun ω ↦ WithTop.coe_le_coe.mpr (show 0 ≤ τ ω from zero_le))
  rw [IsStoppingTime.measurableSpace_const] at hzle
  exact hz.mono hzle le_rfl

/-- Reify the actual shifted observations, equations and walls under the constant
intervention. This uses the same original increments for every row. -/
def cutConstantExperiment : NExp (cut_brownian_ground hB hτ) N n p q where
  observed := cutObserved E.observed hτ
  admitted := E.admitted
  equations := cutEquations hτ E.equations K hK
  normal := cutNormal hτ E.normal
  receipts := by
    let W : PrimitiveWorld (A := Unit) (N := fun _ ↦ N) μ (cutFiltration hτ)
        (fun _ ↦ (E.observed.member ()).sensed) :=
      choiceWorld inp (E.observed.member ()).sensed (fun ω ↦ command ω)
        (measurable_subtype_coe.comp (command_known_cut hτ command hz)) fun ω ↦ (command ω).2.1
    refine ⟨W.emit, W.progressive, ?_⟩
    intro t ω
    funext a
    cases a
    exact hin (τ ω + t) ω

theorem cutConstantExperiment_floor (hf : A674GeneralNoise.FloorOnly E) :
    A674GeneralNoise.FloorOnly (cutConstantExperiment hτ E K hK inp command hz hin) :=
  ⟨hf.activity, hf.upper, hf.links, hf.values⟩

include hin in
/-- The actual causal program at its own strict histories gives exactly the
retained constant receipt at the cut, including at onset. -/
theorem cutConstantExperiment_actual (t : ℝ≥0) (ω : Ω) :
    cutEmit E.observed E.receipts τ t
      (fun a ↦ actionPast t ((cutObserved E.observed hτ).records ⌈t⌉₊ ω a false).val) ω () =
      choiceInput inp (E.observed.member ()).sensed (command ω) := by
  rw [← congrFun (cut_world_actual E.observed E.receipts hτ t ω) ()]
  exact hin (τ ω + t) ω

end Constant
end
end MindFormal.A1553NativeStopping
