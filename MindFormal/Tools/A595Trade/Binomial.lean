import MindFormal.Tools.A595Trade.Bernoulli
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open Polynomial Finset
open scoped BigOperators

theorem comparisonPolynomial_constant (p : ℝ) (m : ℕ) :
    comparisonPolynomial (fun _ ↦ p) m = (C (1-p) + C p * X)^m := by
  simp [comparisonPolynomial]

theorem binomial_polynomial (p q : ℝ) (m : ℕ) :
    (C q + C p * X)^m =
      ∑ j ∈ range (m+1), C ((m.choose j : ℝ)*p^j*q^(m-j)) * X^j := by
  rw [add_comm, add_pow]
  apply sum_congr rfl
  intro j _
  simp only [mul_pow, ← C_pow, ← C_eq_natCast, map_mul]
  ring

theorem comparison_coefficient_constant (p : ℝ) (m j : ℕ) :
    (comparisonPolynomial (fun _ ↦ p) m).coeff j =
      (m.choose j : ℝ)*p^j*(1-p)^(m-j) := by
  rw [comparisonPolynomial_constant, binomial_polynomial, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    have hlt : m < j := by
      have hn := not_lt.mp (fun hh ↦ hj (mem_range.mpr hh))
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]

theorem bernoulliTail_constant (p : ℝ) (m L : ℕ) :
    bernoulliTail (fun _ ↦ p) m L =
      ∑ j ∈ range L, (m.choose j : ℝ)*p^j*(1-p)^(m-j) := by
  simp only [bernoulliTail, comparison_coefficient_constant]

end
end MindFormal.A595Trade
