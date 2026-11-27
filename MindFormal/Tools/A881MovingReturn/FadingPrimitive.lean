import MindFormal.Tools.A881MovingReturn.FadingConvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
set_option linter.style.header false

/-! The real Euler integral supplies the Gauss branch on the entire
negative real axis. Mathlib's ordinary power-series sum alone does not
represent that continuation outside the unit disk. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory

/-- Euler's real representation of ₂F₁(1,b;b+1;x), used here only for
b>1 and x≤0, where this ordinary integral is nonsingular. -/
def gaussEuler (b x : ℝ) : ℝ :=
  b * ∫ u in (0 : ℝ)..1, u ^ (b - 1) / (1 - x * u)

def fadingPrimitive (δ D P k y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, u ^ k / (δ * (D + P * u))

theorem fadingPrimitive_gauss {δ D P k y : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hP : 0 < P) (hk : 0 < k) (hy : 0 < y) :
    fadingPrimitive δ D P k y =
      y ^ (k + 1) / (δ * D * (k + 1)) * gaussEuler (k + 1) (-P * y / D) := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (fun u : ℝ => u ^ k / (δ * (D + P * u))) y (a := 0) (b := 1)
  simp only [smul_eq_mul, mul_zero, mul_one] at hsub
  unfold fadingPrimitive
  rw [← hsub]
  have hi : (∫ u in (0 : ℝ)..1, (y * u) ^ k / (δ * (D + P * (y * u)))) =
      (y ^ k / (δ * D)) * ∫ u in (0 : ℝ)..1, u ^ k / (1 - (-P * y / D) * u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    dsimp only
    rw [Real.mul_rpow hy.le hu.1]
    have hp : 0 < D + P * (y * u) :=
      add_pos_of_pos_of_nonneg hD (mul_nonneg hP.le (mul_nonneg hy.le hu.1))
    have hq : 0 < 1 - (-P * y / D) * u := by
      have hn : (-P * y / D) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD.le) hu.1
      linarith
    field_simp
    ring
  rw [hi, gaussEuler]
  have he : y ^ (k + 1) = y ^ k * y := by rw [Real.rpow_add hy, Real.rpow_one]
  rw [he]
  simp only [add_sub_cancel_right]
  field_simp

theorem fadingPrimitive_derivative (F : FixedSupport) {ν : ℝ} (hν : 0 < ν)
    (hD : 0 < F.D) (t : ℝ) :
    HasDerivAt (fun t => fadingPrimitive F.δ F.D F.base (ν / F.δ) (Real.exp (F.δ * t)))
      (Real.exp (ν * t) / F.pool t) t := by
  let k := ν / F.δ
  let y := Real.exp (F.δ * t)
  let f := fun u : ℝ => u ^ k / (F.δ * (F.D + F.base * u))
  have hk : 0 < k := div_pos hν F.rate_positive
  have hy : 0 < y := Real.exp_pos _
  have hp (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) y) : F.δ * (F.D + F.base * u) ≠ 0 := by
    rw [uIcc_of_le hy.le] at hu
    exact (mul_pos F.rate_positive (add_pos_of_pos_of_nonneg hD
      (mul_nonneg F.base_positive.le hu.1))).ne'
  have hi : IntervalIntegrable f volume 0 y :=
    ((Real.continuous_rpow_const hk.le).continuousOn.div (by fun_prop) hp).intervalIntegrable
  have hm : StronglyMeasurable f := by
    exact ((Real.continuous_rpow_const hk.le).measurable.div (by fun_prop)).stronglyMeasurable
  have hc : ContinuousAt f y :=
    (Real.continuous_rpow_const hk.le).continuousAt.div (by fun_prop) (hp y right_mem_uIcc)
  have hd := intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurableAtFilter hc
  have he := ((hasDerivAt_id t).const_mul F.δ).exp
  have hh := hd.comp t he
  change HasDerivAt (fun t => fadingPrimitive F.δ F.D F.base k (Real.exp (F.δ * t)))
    (Real.exp (ν * t) / F.pool t) t
  apply hh.congr_deriv
  have hkexp : y ^ k = Real.exp (ν * t) := by
    dsimp [y, k]
    rw [← Real.exp_mul]
    congr 1
    field_simp [F.rate_positive.ne']
  have hneg : Real.exp (-F.δ * t) = y⁻¹ := by
    dsimp [y]
    rw [← Real.exp_neg]
    congr 1
    ring
  dsimp only [f, FixedSupport.pool, id_eq]
  rw [hkexp, hneg]
  dsimp only [y] at *
  field_simp [F.rate_positive.ne', (Real.exp_ne_zero (F.δ * t))]
  ring

end
end MindFormal.A881MovingReturn
