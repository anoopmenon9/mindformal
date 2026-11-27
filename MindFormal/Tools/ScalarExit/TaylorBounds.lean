import MindFormal.Tools.ScalarExit.Scale
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- A rational Taylor remainder for arbitrary bounded real exponents. -/
theorem exp_taylor_bound {x M : ℝ} {n : ℕ} (hx : |x| ≤ M)
    (hM : M/(n+1) ≤ 1/2) :
    |Real.exp x-∑ k ∈ Finset.range n,x^k/(k.factorial:ℝ)| ≤ M^n/(n.factorial:ℝ)*2 := by
  have hc : ‖(x:ℂ)‖/(n+1) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right hx (by positivity)).trans hM
  have hb := Complex.exp_bound' (x := (x:ℂ)) (n := n) (by simpa using hc)
  have hr : |Real.exp x-∑ k ∈ Finset.range n,x^k/(k.factorial:ℝ)| ≤
      |x|^n/(n.factorial:ℝ)*2 := by
    convert hb using 1 <;> norm_cast
  exact hr.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx n) (by positivity)) (by norm_num))

/-- Integrating the uniform Taylor remainder gives a certified enclosure.
The polynomial identity is checked algebraically at each numeric use. -/
theorem quadratic_integral_bound (A B a b M : ℝ) (n : ℕ) (hab : a ≤ b)
    (hM : M/(n+1) ≤ 1/2) (hexp : ∀ z ∈ Icc a b, |A*z^2+B*z| ≤ M)
    (P : Polynomial ℝ) (hP : ∀ z, P.derivative.eval z=
      ∑ k ∈ Finset.range n,(A*z^2+B*z)^k/(k.factorial:ℝ)) :
    |(∫ z in a..b,Real.exp (A*z^2+B*z))-(P.eval b-P.eval a)| ≤
      (b-a)*(M^n/(n.factorial:ℝ)*2) := by
  let p := fun z ↦ ∑ k ∈ Finset.range n,(A*z^2+B*z)^k/(k.factorial:ℝ)
  have hp : Continuous p := by unfold p; fun_prop
  have hf : Continuous (fun z ↦ Real.exp (A*z^2+B*z)) := by fun_prop
  have hi : (∫ z in a..b,p z)=P.eval b-P.eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ by simpa only [hP] using P.hasDerivAt z) (hp.intervalIntegrable _ _)
  rw [← hi,← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hp.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := M^n/(n.factorial:ℝ)*2)
    (f := fun z ↦ Real.exp (A*z^2+B*z)-p z) (fun z hz ↦ ?_)
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),mul_comm] using hb
  · rw [uIoc_of_le hab] at hz
    exact exp_taylor_bound (hexp z ⟨hz.1.le,hz.2⟩) hM

end
end MindFormal.ScalarExit
