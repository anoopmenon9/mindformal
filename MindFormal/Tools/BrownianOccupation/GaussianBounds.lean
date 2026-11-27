import MindFormal.Tools.BrownianFiltration
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option linter.style.header false

/-! Gaussian bounds for the Brownian preceding-zero estimate. Reflection
has a factor two; retaining the half in the Gaussian tail is essential.+-/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem gaussian_half_integral {v : ℝ≥0} (hv : 0 < v) :
    ∫ x in Ici (0 : ℝ), gaussianPDFReal 0 v x = 1 / 2 := by
  have hs : Real.sqrt (2 * Real.pi * v) ≠ 0 := ne_of_gt (by positivity)
  have hf : gaussianPDFReal 0 v = fun x : ℝ ↦
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((2 * (v : ℝ))⁻¹) * x ^ 2) := by
    funext x
    simp only [gaussianPDFReal, sub_zero, div_eq_mul_inv]
    congr 2
    ring
  rw [hf, integral_const_mul, integral_Ici_eq_integral_Ioi, integral_gaussian_Ioi]
  have he : Real.pi / (2 * (v : ℝ))⁻¹ = 2 * Real.pi * v := by
    rw [div_inv_eq_mul]
    ring
  rw [he]
  field_simp

/-- The centered Gaussian upper tail, with the factor one half needed
to offset reflection. The proof translates its density and uses the
nonnegative cross term on the upper half-line. -/
theorem gaussian_upper_tail_le {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    2 * (gaussianReal 0 v).real (Ici a) ≤ Real.exp (-a ^ 2 / (2 * v)) := by
  have hshift : (∫ x in Ici (0 : ℝ), gaussianPDFReal 0 v (x + a)) =
      ∫ x in Ici a, gaussianPDFReal 0 v x := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
      (MeasurableEquiv.addRight a).measurableEmbedding (gaussianPDFReal 0 v) (Ici a)
    simpa only [preimage_add_const_Ici, sub_self] using h
  have hf (x : ℝ) (hx : x ∈ Ici 0) : gaussianPDFReal 0 v (x + a) ≤
      Real.exp (-a ^ 2 / (2 * v)) * gaussianPDFReal 0 v x := by
    have hc : -(x + a) ^ 2 / (2 * (v : ℝ)) ≤ -a ^ 2 / (2 * v) + -x ^ 2 / (2 * v) := by
      rw [← add_div]
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (v : ℝ))).mpr
      nlinarith [mul_nonneg hx ha]
    simp only [gaussianPDFReal, sub_zero]
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-a ^ 2 / (2 * v) + -x ^ 2 / (2 * v)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  have hm := setIntegral_mono_on
    ((integrable_gaussianPDFReal 0 v).comp_add_right a).integrableOn
    ((integrable_gaussianPDFReal 0 v).const_mul (Real.exp (-a ^ 2 / (2 * v)))).integrableOn
    measurableSet_Ici hf
  rw [hshift, integral_const_mul, gaussian_half_integral hv] at hm
  have hreal : (gaussianReal 0 v).real (Ici a) = ∫ x in Ici a, gaussianPDFReal 0 v x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 hv.ne', ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Ici (fun x _ ↦ gaussianPDFReal_nonneg 0 v x)
  rw [hreal]
  linarith

/-- Integrating the exponential square bound against the entering
Gaussian gives exactly the square-root horizon ratio. Zero entering
time is included by the Dirac case. -/
theorem gaussian_exp_square_integral (s θ : ℝ≥0) (hθ : 0 < θ) :
    ∫ x, Real.exp (-x ^ 2 / (2 * θ)) ∂gaussianReal 0 s =
      Real.sqrt ((θ : ℝ) / (s + θ)) := by
  by_cases hs : s = 0
  · subst s
    simp [ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < θ from hθ))]
  have hspos : 0 < s := pos_iff_ne_zero.mpr hs
  rw [integral_gaussianReal_eq_integral_smul hs]
  have hf : (fun x : ℝ ↦ gaussianPDFReal 0 s x • Real.exp (-x ^ 2 / (2 * θ))) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * s))⁻¹ *
        Real.exp (-((2 * (s : ℝ))⁻¹ + (2 * (θ : ℝ))⁻¹) * x ^ 2) := by
    funext x
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [hf, integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hθR : (θ : ℝ) ≠ 0 := by exact_mod_cast hθ.ne'
  field_simp
  ring

end
end MindFormal.BrownianOccupation
