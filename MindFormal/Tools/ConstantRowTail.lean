import MindFormal.Tools.ConstantIntegral
import MindFormal.Tools.LocalNoise
set_option linter.style.header false

namespace MindFormal.ItoFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal BigOperators

/-- A constant loading of the actual common-ground sources has the same
row-norm maximal tail as its stochastic integral. Correlation between
members or between loading rows is unrestricted. The bound uses the source
family's joint Brownian-filtration hypotheses, not independent output rows. -/
theorem constant_row_tail {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ F B)
    (row : J → ℝ) (H : ℝ≥0) {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hrow : ∑ j, (row j) ^ 2 ≤ σ ^ 2) :
    μ.real {ω | ∃ t ≤ H, b ≤ |∑ j, row j * B j t ω|} ≤
      2 * Real.exp (-b ^ 2 / (2 * (σ ^ 2 * H))) := by
  let f : J → Lp ℝ 2 (predMeasure F μ H) := fun j ↦ constRow H (row j)
  have hf : ∀ᵐ z ∂predMeasure F μ H, ∑ j, (f j z) ^ 2 ≤ σ ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun j ↦ coeFn_constRow (ℱ := F) (μ := μ) H (row j)]
      with z hz
    simpa only [f, hz] using hrow
  have hsub : {ω | ∃ t ≤ H, b ≤ |∑ j, row j * B j t ω|} ≤ᵐ[μ]
      {ω | ∃ t ≤ H, b ≤ |itoVecCont B H f t ω|} := by
    filter_upwards [itoVecCont_constRow hB H row,
      ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero] with ω he hz
    rintro ⟨t, ht, hb⟩
    refine ⟨t, ht, ?_⟩
    simpa only [f, he t, min_eq_left ht, hz, sub_zero] using hb
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (itoVecCont_exp_bounded hB f hσ hf H hb)

/-- The projected row is charged after projection. A zero row-norm bound
forces the linear combination to vanish and pays exactly zero. -/
theorem constant_projected_tail {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ F B)
    (row : J → ℝ) (H : ℝ≥0) {b σ : ℝ} (hb : 0 < b)
    (hrow : ∑ j, (row j) ^ 2 ≤ σ ^ 2) :
    μ.real {ω | ∃ t ≤ H, b ≤ |∑ j, row j * B j t ω|} ≤ projectedNoisePrice b σ H := by
  classical
  by_cases hσ : σ = 0
  · have hz (j : J) : row j = 0 := by
      have hj := Finset.single_le_sum (f := fun k ↦ (row k)^2)
        (fun k _ ↦ sq_nonneg (row k)) (Finset.mem_univ j)
      rw [hσ] at hrow
      nlinarith [sq_nonneg (row j)]
    simp only [hz, zero_mul, Finset.sum_const_zero, abs_zero]
    have hn : ¬ b ≤ 0 := not_le.mpr hb
    simp [hn, projectedNoisePrice, hσ]
  · have hpos : 0 < |σ| := abs_pos.mpr hσ
    have h := constant_row_tail hB row H hb hpos (by simpa using hrow)
    simpa only [projectedNoisePrice, ite_eq_right hσ, sq_abs] using h

end
end MindFormal.ItoFiltration
