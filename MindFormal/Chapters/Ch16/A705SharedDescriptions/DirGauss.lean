import MindFormal.Tools.ReflectedOU.Consequences

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38 tools: elementary bounds for a centered Gaussian law: an interval's mass is at most its
length times the peak density; half the mass lies above zero; hence the upper tail beyond `c ≥ 0` is
at least `1/2 − c/√(2πv)`, and the half-normal law puts at most `2α/(χ√(2π))` below `α`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

theorem gauss_Ioo_le {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Ioo a b) ≤ (b - a) / √(2 * π * v) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioo fun x _ ↦ gaussianPDFReal_nonneg 0 v x)]
  have hpk : ∀ x, gaussianPDFReal 0 v x ≤ (√(2 * π * v))⁻¹ := by
    intro x
    rw [gaussianPDFReal_def]
    simp only
    have h1 : rexp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (x - 0) ^ 2 / (2 * (v : ℝ)) := by positivity
      linarith [neg_div (2 * (v : ℝ)) ((x - 0) ^ 2)]
    have h2 : 0 ≤ (√(2 * π * v))⁻¹ := by positivity
    nlinarith
  calc ∫ x in Ioo a b, gaussianPDFReal 0 v x ≤ ∫ x in Ioo a b, (√(2 * π * v))⁻¹ := by
        apply setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
          (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
        intro x _; exact hpk x
    _ = (b - a) / √(2 * π * v) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]
        ring

theorem gauss_Ici_zero {v : ℝ≥0} (hv : v ≠ 0) : (gaussianReal 0 v).real (Ici 0) = 1 / 2 := by
  have hsym : (gaussianReal 0 v).real (Iic 0) = (gaussianReal 0 v).real (Ici 0) := by
    have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    rw [neg_zero] at h
    have hm : MeasurableSet (Ici (0 : ℝ)) := measurableSet_Ici
    conv_rhs => rw [← h]
    rw [map_measureReal_apply (by fun_prop) hm]
    congr 1; ext x; simp
  have hzero : (gaussianReal 0 v).real {0} = 0 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv, Measure.restrict_singleton]
    simp
  have h1 : Iic (0 : ℝ) ∪ Ici 0 = univ := by ext x; simp
  have h2 : Iic (0 : ℝ) ∩ Ici 0 = {0} := by ext x; simp [le_antisymm_iff]
  have hu := measureReal_union_add_inter (μ := gaussianReal 0 v) (s := Iic (0 : ℝ)) (t := Ici (0 : ℝ))
    measurableSet_Ici
  rw [h1, h2, probReal_univ, hzero] at hu
  linarith

/-- The upper tail of a centered Gaussian beyond `c ≥ 0`. -/
theorem gauss_tail_ge {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    1 / 2 - c / √(2 * π * v) ≤ (gaussianReal 0 v).real (Ici c) := by
  have hsplit : Ici (0 : ℝ) ⊆ Ioo 0 c ∪ Ici c ∪ {0} := by
    intro x hx
    simp only [mem_Ici] at hx
    rcases eq_or_lt_of_le hx with h | h
    · right; exact h.symm
    · rcases lt_or_ge x c with h' | h'
      · left; left; exact ⟨h, h'⟩
      · left; right; exact h'
  have h1 := measureReal_mono hsplit (μ := gaussianReal 0 v)
  have h2 := measureReal_union_le (μ := gaussianReal 0 v) (Ioo 0 c ∪ Ici c) {0}
  have h3 := measureReal_union_le (μ := gaussianReal 0 v) (Ioo 0 c) (Ici c)
  have hzero : (gaussianReal 0 v).real {0} = 0 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv, Measure.restrict_singleton]
    simp
  have h4 := gauss_Ioo_le hv hc
  rw [gauss_Ici_zero hv] at h1
  rw [sub_zero] at h4
  linarith

/-- The half-normal law puts at most `2α/(χ√(2π))` below `α`. -/
theorem halfNormal_Iio_le {χ α : ℝ} (hχ : 0 < χ) (hα : 0 < α) :
    (ReflectedOU.halfNormal χ).real (Iio α) ≤ 2 * α / (χ * √(2 * π)) := by
  have hv : (χ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hχ)).ne'
  unfold ReflectedOU.halfNormal
  rw [map_measureReal_apply measurable_abs measurableSet_Iio]
  have he : abs ⁻¹' Iio α = Ioo (-α) α := by
    ext x; simp only [mem_preimage, mem_Iio, mem_Ioo, abs_lt]
  rw [he]
  have h := gauss_Ioo_le hv (show -α ≤ α by linarith)
  have hs : √(2 * π * ((χ ^ 2).toNNReal : ℝ)) = χ * √(2 * π) := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), mul_comm (2 * π), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hχ.le]
  rw [hs] at h
  have e : (α - -α) / (χ * √(2 * π)) = 2 * α / (χ * √(2 * π)) := by ring
  linarith

end
end MindFormal.A705SharedDescriptions
