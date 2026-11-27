import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option linter.style.header false

/-! Abel regularization of the odd-cosine expansion of the interval's
constant function. The complex arctangent gives a uniform bound before the
regularization parameter tends to one. -/

namespace MindFormal.BrownianAbsorption
noncomputable section
open Filter Topology

/-- 02.20 / 03.19: the real part of the arctangent inside its unit disc is
an Abel-regularized odd-cosine expansion. Its boundary limit is used only
at points strictly inside the absorbing interval. -/
def abelKernel (ρ θ : ℝ) : ℝ :=
  (Complex.arctan ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re

/-- 02.20 / 03.19: the regularized cosine series is absolutely convergent
for a nonnegative parameter below one and sums to the stated kernel. -/
theorem hasSum_abelKernel {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (θ : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * ρ ^ (2 * m + 1) /
      (2 * m + 1 : ℕ) * Real.cos ((2 * m + 1 : ℕ) * θ)) (abelKernel ρ θ) := by
  have hz : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    simpa [Complex.norm_exp, abs_of_nonneg hρ₀] using hρ₁
  have hs := Complex.hasSum_re (Complex.hasSum_arctan hz)
  change HasSum _ (Complex.arctan ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re
  convert hs using 1
  ext m
  have he : ((2 * m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
      ((((2 * m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have heq : (-1 : ℂ) ^ m * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^
      (2 * m + 1) / (2 * m + 1 : ℕ) =
      (((-1 : ℝ) ^ m * ρ ^ (2 * m + 1) / (2 * m + 1 : ℕ) : ℝ) : ℂ) *
        Complex.exp (((((2 * m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul, he]
    push_cast
    ring
  rw [heq, Complex.re_ofReal_mul]
  simp [Complex.exp_re]

/-- 02.20 / 03.19: each Abel cosine term is dominated by a summable
geometric sequence, uniformly over its spatial argument. -/
theorem norm_abelTerm_le {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (m : ℕ) (θ : ℝ) :
    ‖(-1 : ℝ) ^ m * ρ ^ (2 * m + 1) / (2 * m + 1 : ℕ) *
      Real.cos ((2 * m + 1 : ℕ) * θ)‖ ≤ ρ ^ m := by
  have hn : (1 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2*m+1)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hρ₀,
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ ρ ^ (2 * m + 1) / (2 * m + 1 : ℕ) :=
      mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    _ ≤ ρ ^ (2 * m + 1) := div_le_self (by positivity) hn
    _ ≤ ρ ^ m := pow_le_pow_of_le_one hρ₀ hρ₁.le (by omega)

/-- 02.20 / 03.19: for a parameter inside the unit disc the regularized
kernel is measurable, by its convergent series of continuous cosine terms. -/
theorem measurable_abelKernel {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Measurable (abelKernel ρ) := by
  have ht : Tendsto (fun n θ ↦ ∑ m ∈ Finset.range n,
      (-1 : ℝ) ^ m * ρ ^ (2 * m + 1) / (2 * m + 1 : ℕ) *
        Real.cos ((2 * m + 1 : ℕ) * θ)) atTop (𝓝 (abelKernel ρ)) :=
    tendsto_pi_nhds.2 fun θ ↦ (hasSum_abelKernel hρ₀ hρ₁ θ).tendsto_sum_nat
  exact measurable_of_tendsto_metrizable (fun n ↦ by fun_prop) ht

/-- 02.20 / 03.19: the arctangent kernel is half the argument of its
defining fractional-linear transform. This identity also holds at the
interior boundary limit of the unit disc. -/
theorem abelKernel_eq_arg (ρ θ : ℝ) :
    abelKernel ρ θ =
      ((1 + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) /
        (1 - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)).arg / 2 := by
  simp [abelKernel, Complex.arctan, Complex.mul_re, Complex.log_im]
  ring

/-- 02.20 / 03.19: all regularized kernels have a single parameter-free
bound. It permits dominated convergence for a killed finite measure. -/
theorem norm_abelKernel_le (ρ θ : ℝ) : ‖abelKernel ρ θ‖ ≤ Real.pi / 2 := by
  rw [abelKernel_eq_arg, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)

/-- 02.20 / 03.19: at a point where the cosine is positive, the boundary
value of the Abel kernel is pi/4. No claim is made at either absorbing
endpoint. -/
theorem tendsto_abelKernel {θ : ℝ} (hθ : 0 < Real.cos θ) :
    Tendsto (fun ρ : ℝ ↦ abelKernel ρ θ) (𝓝 1) (𝓝 (Real.pi / 4)) := by
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hzre : z.re = Real.cos θ := by simp [z, Complex.exp_re]
  have hzim : z.im = Real.sin θ := by simp [z, Complex.exp_im]
  have hden : (1 - z * Complex.I) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [Complex.mul_im, hzre] at hi
    linarith
  have hnorm : 0 < (1 - z * Complex.I).normSq :=
    Complex.normSq_pos.mpr hden
  have hr : ((1 + z * Complex.I) / (1 - z * Complex.I)).re = 0 := by
    rw [Complex.div_re, ← add_div]
    apply (div_eq_zero_iff).2
    left
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, zero_sub, Complex.sub_re, sub_neg_eq_add,
      Complex.add_im, Complex.one_im, Complex.mul_im, add_zero, zero_add,
      Complex.sub_im, mul_neg]
    rw [hzre, hzim]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hi : 0 < ((1 + z * Complex.I) / (1 - z * Complex.I)).im := by
    rw [Complex.div_im, ← sub_div]
    apply div_pos _ hnorm
    simp [Complex.mul_re, Complex.mul_im]
    nlinarith [hθ, hzre]
  have ha : ((1 + z * Complex.I) / (1 - z * Complex.I)).arg = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨hr, hi⟩
  have hc : ContinuousAt (fun ρ : ℝ ↦
      (1 + (ρ : ℂ) * z * Complex.I) / (1 - (ρ : ℂ) * z * Complex.I)) 1 := by
    fun_prop (disch := simpa using hden)
  have hslit : (1 + z * Complex.I) / (1 - z * Complex.I) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hi))
  have hc' : Tendsto (fun ρ : ℝ ↦
      (1 + (ρ : ℂ) * z * Complex.I) / (1 - (ρ : ℂ) * z * Complex.I))
      (𝓝 1) (𝓝 ((1 + z * Complex.I) / (1 - z * Complex.I))) := by
    simpa only [Complex.ofReal_one, one_mul] using hc.tendsto
  have hh := ((Complex.continuousAt_arg hslit).tendsto.comp hc').div_const 2
  rw [ha, show Real.pi / 2 / 2 = Real.pi / 4 by ring] at hh
  simpa only [abelKernel_eq_arg, z, Function.comp_def] using hh

end
end MindFormal.BrownianAbsorption
