import MindFormal.Tools.A695LogicPaper.UnitSampler

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram

/-- A dyadic grid gives an explicit finite tolerance design with one
accepted attempt and no rejection. The interpreter still computes its counts
and cumulative row; only the rejection loss vanishes. -/
theorem finite_grid_tolerance (m : ℕ) (R : ℝ) (hR : 0≤R) {ε : ℝ} (hε : 0<ε) :
    ∃ digits : ℕ,1≤2^digits ∧
      R*((m : ℝ)/(2^digits : ℕ))<ε ∧ rejectionPrice (2^digits) 1=0 := by
  have hden : 0<R*(m : ℝ)+1 := by positivity
  obtain ⟨digits,hd⟩ := exists_pow_lt_of_lt_one
    (div_pos hε hden) (by norm_num : (1/2 : ℝ)<1)
  have hpNat : 0<(2 : ℕ)^digits := by positivity
  refine ⟨digits,by omega,?_,dyadic_no_rejection digits 1 (by omega)⟩
  have hmul := (lt_div_iff₀ hden).mp hd
  have hpow : (0 : ℝ)≤(1/2 : ℝ)^digits := by positivity
  have hsmall : (R*(m : ℝ))*(1/2 : ℝ)^digits<ε := by nlinarith
  rw [div_pow,one_pow] at hsmall
  simpa only [Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,one_mul,mul_assoc] using hsmall

end MindFormal.A695LogicPaper.SecurityProgram
