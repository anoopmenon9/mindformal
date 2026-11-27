import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried

theorem short_exponential {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1/2) :
    t/2 ≤ 1-Real.exp (-t) ∧ 1-Real.exp (-t) ≤ t := by
  have hn := Real.add_one_le_exp (-t)
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t)
    (Real.exp_pos (-t)).le
  have he : Real.exp t*Real.exp (-t)=1 := by rw [←Real.exp_add]; simp
  rw [he] at hp
  constructor <;> nlinarith

end MindFormal.A595Carried
