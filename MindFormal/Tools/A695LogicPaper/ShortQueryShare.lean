import MindFormal.Tools.A617Judgment.EpisodeQueryClosed

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.ShortQuery
noncomputable section
open A617Judgment.Episodes

theorem first_tail_le_time (t : ℝ) : firstTail 1 t ≤ t := by
  have hh := Real.add_one_le_exp (-t)
  simp only [firstTail,neg_one_mul]
  linarith

/-- The denominator retains every competing column contribution. -/
theorem share_remainder {D B C h s : ℝ}
    (hD : 0 < D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hsh : s ≤ h) :
    |queryShare 1 D B C s-C/D*firstTail 1 s| ≤
      C*B/D^2*h*firstTail 1 s := by
  let q := firstTail 1 s
  have hq : 0 ≤ q := firstTail_nonneg (by norm_num) hs
  have hqh : q ≤ h := (first_tail_le_time s).trans hsh
  have hden : 0 < D+B*q := by positivity
  have hnum : 0 ≤ C*B*q^2 := by positivity
  have he : C/D*q-C*q/(D+B*q)=C*B*q^2/(D*(D+B*q)) := by
    field_simp
    ring
  have hdenle : D*D ≤ D*(D+B*q) := by nlinarith [mul_nonneg hB hq]
  have hbound := div_le_div_of_nonneg_left hnum (mul_pos hD hD) hdenle
  have he' : C*B*q^2/(D*D) ≤ C*B/D^2*h*q := by
    have hqq : q^2 ≤ h*q := by nlinarith
    convert mul_le_mul_of_nonneg_left hqq
      (show 0 ≤ C*B/D^2 by positivity) using 1 <;> ring
  rw [queryShare_filter_form]
  change |C*q/(D+B*q)-C/D*q| ≤ _
  rw [abs_sub_comm,he,abs_of_nonneg (div_nonneg hnum (mul_pos hD hden).le)]
  exact hbound.trans he'

end
end MindFormal.A695LogicPaper.ShortQuery
