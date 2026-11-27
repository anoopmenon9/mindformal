import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section

/-- A strictly positive original amplitude can make the two 18-coordinate
excursion prices smaller than any prescribed positive failure allowance.
The displayed exponential prices, rather than an assumed good event, are
what this elementary choice bounds. -/
theorem positive_noise_choice {b H p : ℝ} (hb : 0<b) (hH : 0<H) (hp : 0<p) :
    ∃ ε,0<ε ∧ 72*Real.exp (-(b^2/(2*ε^2*H)))<p := by
  let ε := b*Real.sqrt (p/(288*(H+1)))
  have hden : 0<288*(H+1) := by positivity
  have hε : 0<ε := mul_pos hb (Real.sqrt_pos.2 (div_pos hp hden))
  have hs : ε^2*(288*(H+1))=p*b^2 := by
    dsimp only [ε]
    rw [mul_pow,Real.sq_sqrt (div_pos hp hden).le]
    field_simp
  let X := b^2/(2*ε^2*H)
  have hX : 0<X := div_pos (pow_pos hb 2) (by positivity)
  have he : X≤Real.exp X := by linarith [Real.add_one_le_exp X]
  have hi : Real.exp (-X)≤1/X := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le hX he
  have hr : 1/X=2*ε^2*H/b^2 := by
    dsimp only [X]
    field_simp
  have hf : 144*ε^2*H/b^2<p := by
    apply (div_lt_iff₀ (pow_pos hb 2)).2
    nlinarith [sq_nonneg ε,mul_pos hp (pow_pos hb 2)]
  refine ⟨ε,hε,?_⟩
  have hh := mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤72)
  rw [hr] at hh
  apply hh.trans_lt
  convert hf using 1
  ring

end
end MindFormal.A640Settings
