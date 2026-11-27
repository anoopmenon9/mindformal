import MindFormal.Tools.A617Judgment.PulseBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

theorem exp_minus_hundred:Real.exp (-100:ℝ)≤1/10^30:=by
  have he:Real.exp (-100:ℝ)=Real.exp (-1:ℝ)^100:=by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le A617Judgment.exp_neg_one_upper 100).trans (by norm_num)

theorem preparation_decay_numeric:
    (3/25)*(1+1000000*(1/5000))*
      Real.exp (-1000000*(1-3*(1/50000))*(1/5000))<(1:ℝ)/10^12:=by
  have he:Real.exp (-1000000*(1-3*(1/50000))*(1/5000))≤(1:ℝ)/10^30:=
    (Real.exp_le_exp.mpr (by norm_num : (-1000000:ℝ)*(1-3*(1/50000))*(1/5000)≤-100)).trans exp_minus_hundred
  nlinarith

end
end MindFormal.A640SharedReports
