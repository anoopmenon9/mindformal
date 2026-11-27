import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
set_option linter.style.header false

/-! The bounded change of variables in ST8. These scalar calculations
retain the trace velocity and cancel it by the ordinary product rule.
They contain no stochastic integral with a future-dependent integrand. -/
namespace MindFormal.A617Settling
noncomputable section
open Set

def multiplier (η C : ℝ) : ℝ := Real.exp (-η * C ^ 2 / 2)

theorem multiplier_pos (η C : ℝ) : 0 < multiplier η C := Real.exp_pos _

theorem multiplier_bounds {η C : ℝ} (hη : 0 ≤ η) (hC : C ∈ Icc (0 : ℝ) 1) :
    Real.exp (-η / 2) ≤ multiplier η C ∧ multiplier η C ≤ 1 := by
  rcases hC with ⟨hC0, hC1⟩
  have hsq : C ^ 2 ≤ 1 := by nlinarith [sq_nonneg C]
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hη]
  · change Real.exp (-η * C ^ 2 / 2) ≤ 1
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hη) (sq_nonneg C)) (by norm_num)

theorem multiplier_inverse (η C v : ℝ) :
    Real.exp (η * C ^ 2 / 2) * (multiplier η C * v) = v := by
  rw [← mul_assoc, multiplier, ← Real.exp_add]
  ring_nf
  simp

theorem transformed_control {η C v K : ℝ} (hη : 0 ≤ η)
    (hC : C ∈ Icc (0 : ℝ) 1) (hK : |multiplier η C * v| ≤ K) :
    |v| ≤ Real.exp (η / 2) * K := by
  rcases hC with ⟨hC0, hC1⟩
  rw [← multiplier_inverse η C v, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ hK (abs_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hsq : C ^ 2 ≤ 1 := by nlinarith [sq_nonneg C]
  nlinarith [mul_le_mul_of_nonneg_left hsq hη]

theorem multiplier_hasDerivAt (η C : ℝ) :
    HasDerivAt (multiplier η) (-η * C * multiplier η C) C := by
  have h := (((hasDerivAt_id C).pow 2).const_mul (-η)).div_const 2
  convert h.exp using 1
  · rfl
  · dsimp [multiplier]
    ring

/-- The finite-variation multiplier cancels precisely III's complete
trace-velocity term. No value or error coordinate is identified with the
other kind. This algebra is used after the native D4 chain rule. -/
theorem transformed_writer (η C Cdot u v : ℝ) :
    multiplier η C * (η * C * (u + (Cdot - C) * v)) +
      (-η * C * multiplier η C) * Cdot * v =
    η * C * multiplier η C * u - η * C ^ 2 * (multiplier η C * v) := by
  ring

/-- ST9's moving scalar damping and source term, with the complete gain
and drive retained. The numerical inequalities use only their evaluated
source bounds; they do not fix a coefficient of the learning equation. -/
theorem structural_bounds {M x C e : ℝ} (hM : M ∈ Icc (1 : ℝ) (3 / 2))
    (hx : 0 ≤ x) (hC : C ∈ Icc (0 : ℝ) 1) (he : e ∈ Icc (0 : ℝ) 3) :
    x/2 ≤ M*x*(1+C)/2 ∧
      0 ≤ M*C*(e+x)/2 ∧
      M*C*(e+x)/2 ≤ 3 + M*x*(1+C)/2 := by
  rcases hM with ⟨hM0, hM1⟩
  rcases hC with ⟨hC0, hC1⟩
  rcases he with ⟨he0, he1⟩
  have hMC : 0 ≤ M*C := mul_nonneg (by linarith : 0 ≤ M) hC0
  have hMCle : M*C ≤ 3/2 :=
    (mul_le_mul_of_nonneg_left hC1 (by linarith : 0 ≤ M)).trans (by simpa using hM1)
  have hxM : x ≤ M*x := by nlinarith
  have hxMC : 0 ≤ M*x*C := mul_nonneg (mul_nonneg (by linarith) hx) hC0
  have hsource : M*C*e ≤ 9/2 :=
    (mul_le_mul_of_nonneg_left he1 hMC).trans (by nlinarith)
  constructor
  · nlinarith
  constructor
  · positivity
  · nlinarith

end
end MindFormal.A617Settling
