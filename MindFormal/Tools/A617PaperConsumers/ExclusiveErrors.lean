import MindFormal.Tools.A617PaperConsumers.Information

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Page

variable {Y : Type*} [MeasurableSpace Y]

/-- Third answers and refusals count as errors in both exclusive tasks. -/
theorem exclusive_errors (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B : Set Y} (hA : MeasurableSet A) (_hB : MeasurableSet B) (hAB : Disjoint A B) :
    1 - totalVariation μ ν ≤ μ.real Aᶜ + ν.real Bᶜ := by
  have hsub : A ⊆ Bᶜ := fun y hya hyb ↦ Set.disjoint_left.mp hAB hya hyb
  have he := binary_errors_lower μ ν hA.compl
  simp only [compl_compl] at he
  have hl : ν.real A ≤ ν.real Bᶜ := measureReal_mono (μ := ν) hsub
  linarith

theorem exclusive_information (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    {ε : ℝ} (ha : μ.real Aᶜ ≤ ε) (hb : ν.real Bᶜ ≤ ε) :
    1 - 2 * ε ≤ totalVariation μ ν := by
  linarith [exclusive_errors μ ν hA hB hAB]

theorem common_law_obstruction (μ : Measure Y) [IsProbabilityMeasure μ]
    {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    1 ≤ μ.real Aᶜ + μ.real Bᶜ := by
  have hu := measureReal_union hAB hB (μ := μ)
  have hle : μ.real (A∪B) ≤ 1 := measureReal_le_one
  linarith [probReal_add_probReal_compl (μ := μ) hA,
    probReal_add_probReal_compl (μ := μ) hB]

/-- Any fixed count admits a strictly positive but smaller revealing rate
whose informational error is still above the requested tolerance. -/
theorem no_uniform_evidence_count (m : ℕ) {ε : ℝ} (he0 : 0 < ε) (he1 : ε < 1 / 2) :
    ∃ π : ℝ, 0 < π ∧ π < 1 ∧ ε < (1 / 2 : ℝ) * (1 - π) ^ m := by
  have hb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
      1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hh := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - p)
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg p)]
  let π := (1 - 2 * ε) / (2 * ((m : ℝ) + 1))
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd : 0 < 2 * ((m : ℝ) + 1) := by positivity
  have hp0 : 0 < π := div_pos (by linarith) hd
  have hp1 : π < 1 := (div_lt_one hd).mpr (by linarith)
  have heq : π * (2 * ((m : ℝ) + 1)) = 1 - 2 * ε := by
    dsimp [π]; field_simp
  refine ⟨π, hp0, hp1, ?_⟩
  have hh := hb π hp0.le hp1.le m
  nlinarith

end
end MindFormal.A617PaperConsumers
