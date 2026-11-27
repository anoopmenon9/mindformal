import MindFormal.Tools.A617Settling.OriginalIntegral
set_option linter.style.header false

/-! The predictable loading energy of the original one-source row and
its bounded adapted multiplier. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

theorem unitClass_one (T : ℝ≥0) :
    (ScalarExit.unitClass (μ := μ) (ℱ := ℱ) T : ℝ≥0 × Ω → ℝ) =ᵐ[predMeasure ℱ μ T]
      fun _ ↦ 1 := by
  have hs : ∀ᵐ z ∂predMeasure ℱ μ T, z ∈ Ioc 0 T ×ˢ (univ : Set Ω) := by
    rw [predMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T
      MeasurableSet.univ)
  filter_upwards [coeFn_emb T (rect (show (0 : ℝ≥0) ≤ T from bot_le) le_rfl
    (F := univ) MeasurableSet.univ), hs] with z hz hs
  change (emb μ T (rect bot_le le_rfl (F := univ) MeasurableSet.univ) :
    ℝ≥0 × Ω → ℝ) z = 1
  rw [hz, uncurry_rect]
  simp only [Set.indicator_of_mem hs]

omit [Fintype J] in
theorem originalRow_coe (T : ℝ≥0) (j : J) (σ : ℝ) :
    ∀ᵐ z ∂predMeasure ℱ μ T, ∀ k,
      originalRow (μ := μ) (ℱ := ℱ) T j σ k z = if k = j then σ else 0 := by
  filter_upwards [unitClass_one (μ := μ) (ℱ := ℱ) T,
    Lp.coeFn_smul σ (ScalarExit.unitClass (μ := μ) (ℱ := ℱ) T),
    Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ T)] with z hu hs hz k
  by_cases h : k = j
  · simp only [originalRow, h, ite_true, hs, Pi.smul_apply, smul_eq_mul, hu, mul_one]
  · simp only [originalRow, h, ite_false, hz, Pi.zero_apply]

theorem originalRow_bound (T : ℝ≥0) (j : J) (σ : ℝ) :
    ∀ᵐ z ∂predMeasure ℱ μ T,
      ∑ k, (originalRow (μ := μ) (ℱ := ℱ) T j σ k z) ^ 2 ≤ σ ^ 2 := by
  filter_upwards [originalRow_coe (μ := μ) (ℱ := ℱ) T j σ] with z hz
  simp [hz]

theorem weighted_originalRow_bound (T : ℝ≥0) (j : J) (σ : ℝ)
    (w : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ 1) :
    ∀ᵐ z ∂predMeasure ℱ μ T,
      ∑ k, (mulWeightOn T w hw hC
        (originalRow (μ := μ) (ℱ := ℱ) T j σ k) z) ^ 2 ≤ σ ^ 2 := by
  have hs : ∀ᵐ z ∂predMeasure ℱ μ T, z ∈ Ioc 0 T ×ˢ (univ : Set Ω) := by
    rw [predMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T
      MeasurableSet.univ)
  filter_upwards [originalRow_coe (μ := μ) (ℱ := ℱ) T j σ,
    ae_all_iff.mpr (fun k ↦ coeFn_mulWeightOn T w hw hC
      (originalRow (μ := μ) (ℱ := ℱ) T j σ k)), hs] with z hz hwz hs
  simp_rw [hwz, hz]
  have hsq : (w z.1 z.2) ^ 2 ≤ 1 := by
    have h := hC z.1 ⟨bot_le, hs.1.2⟩ z.2
    nlinarith only [sq_abs (w z.1 z.2), abs_nonneg (w z.1 z.2), h]
  simpa [mul_pow] using mul_le_mul_of_nonneg_right hsq (sq_nonneg σ)

end
end MindFormal.A617Settling
