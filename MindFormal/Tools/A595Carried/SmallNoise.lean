import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section

/-- A fixed positive finite corridor and any positive failure allowance
admit strictly positive scalar innovations. This is a finite choice. -/
theorem exists_positive_noise {K b H δ : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    (hH : 0 < H) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ K * Real.exp (-(b^2 / (2*ε^2*H))) < δ := by
  let A := K/δ+1
  have hA : 0 < A := by dsimp only [A]; positivity
  let ε := b/Real.sqrt (2*H*A)
  have hden : 0 < 2*H*A := by positivity
  have hε : 0 < ε := div_pos hb (Real.sqrt_pos.mpr hden)
  have he : b^2/(2*ε^2*H)=A := by
    dsimp only [ε]
    rw [div_pow,Real.sq_sqrt hden.le]
    field_simp
  have hEA : A < Real.exp A := by linarith [Real.add_one_le_exp A]
  have hexp : Real.exp (-A) < 1/A := by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (Real.exp_pos A) hA).mpr hEA
  have hKA : K/A < δ := by
    apply (div_lt_iff₀ hA).mpr
    dsimp only [A]
    field_simp
    nlinarith
  refine ⟨ε,hε,?_⟩
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hexp.le hK
  exact hh.trans_lt (by simpa only [div_eq_mul_inv,one_mul] using hKA)

end
end MindFormal.A595Carried
