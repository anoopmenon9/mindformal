/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.OrderedPool
import MindFormal.Tools.A716RecallConsumers.HistoryPassage

/-! The complete ordered pool is read by the constructed calibrated probe. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory BrownianAbsorption
open scoped NNReal BigOperators
open A699Shared

variable {N n : ℕ} {V Λ J : Type*} [Fintype Λ]
  {I : EquationInstance N n V Λ J}

namespace OrderedHistoryData
variable {C : HeldComparison I} (D : OrderedHistoryData C)

theorem ordered_probability (P : RecallCoefficients I.drift)
    (x e : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    (rectify : ∀ z, I.transform.ψ z = max z 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {χ α : ℝ}
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * I.activity.ν) * α < χ) (H : ℝ≥0) :
    (∀ k ≤ D.count, mindTrace (C.path (D.start k)) = D.traces k) ∧
    (∀ i, ((mindRelation (C.path (D.start D.count)) i, 1) : AugRow N) = D.row P i) ∧
    (∀ i, normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift e 0 (D.star x)) i = D.target P x e i) ∧
    (∀ i, μ.real {ω | ∃ t ≤ H, α ≤ calibratedReference hB I.activity.ν χ α
        (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift e 0 (D.star x)) i) (min (x i) α) H t ω} =
      historyPassage I.activity.ν χ α (D.target P x e i) (x i) H) ∧
    (∀ i, α ≤ x i → historyPassage I.activity.ν χ α (D.target P x e i) (x i) H = 1) ∧
    (∀ i, historyPassage I.activity.ν χ 0 (D.target P x e i) (x i) H = 1) ∧
    (∀ i, historyPassage I.activity.ν χ α (D.target P x e i) (x i) 0 =
      if α ≤ x i then 1 else 0) ∧
    (0 < α → 0 < H →
      (∀ i, Summable (fun j ↦ |mixedCosineTerm
        (ell H (calibratedLength I.activity.ν χ (D.target P x e i) α))
        (Real.pi / (2 * calibratedLength I.activity.ν χ (D.target P x e i) α) *
          calibratedTransform I.activity.ν χ (D.target P x e i) (x i)) j|)) ∧
      (∀ i K, |calibratedPassage I.activity.ν χ (D.target P x e i) α (x i) H -
        (1 - (4 / Real.pi) * ∑ j ∈ Finset.range K,
          mixedCosineTerm (ell H (calibratedLength I.activity.ν χ (D.target P x e i) α))
            (Real.pi / (2 * calibratedLength I.activity.ν χ (D.target P x e i) α) *
              calibratedTransform I.activity.ν χ (D.target P x e i) (x i)) j)| ≤
        (4 / Real.pi) * magnitude (ell H (calibratedLength I.activity.ν χ
          (D.target P x e i) α)) K /
          (1 - Real.exp (-8 * ell H (calibratedLength I.activity.ν χ (D.target P x e i) α) *
            ((K : ℝ) + 1)))) ∧
      (0 < calibratedPassage I.activity.ν χ 0 α 0 H ∧
        ∀ i, calibratedPassage I.activity.ν χ 0 α 0 H ≤
          historyPassage I.activity.ν χ α (D.target P x e i) (x i) H)) := by
  refine ⟨D.traces_eq, D.rows_eq P, D.target_eq P x e rectify, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [D.target_eq P x e rectify]
    exact history_reference_probability hB I.activity.ν_pos hα hχ
      (D.target_nonneg P x e i) (hx i) H
  · intro i hi
    simp only [historyPassage, ite_eq_left hi]
  · intro i
    simp only [historyPassage, ite_eq_left (hx i)]
  · intro i
    simp only [historyPassage, le_refl, ↓reduceIte]
  · intro ha hH
    refine ⟨fun i ↦ calibrated_passage_summable I.activity.ν_pos ha hχ
      (D.target_nonneg P x e i) (show (0 : ℝ) < H from hH) (x i),
      fun i K ↦ calibrated_passage_truncation I.activity.ν_pos ha hχ
        (D.target_nonneg P x e i) (show (0 : ℝ) < H from hH) K, ?_⟩
    have hf := historyPassage_floor hB I.activity.ν_pos ha hχ hH
    exact ⟨hf.1, fun i ↦ hf.2 _ _ (D.target_nonneg P x e i) (hx i)⟩

end OrderedHistoryData
end
end MindFormal.A716RecallConsumers
