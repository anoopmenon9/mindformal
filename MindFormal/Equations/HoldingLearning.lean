import MindFormal.Equations.Holding
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 05.26, 04.26.
For a positive rate, a held target strictly below need, and a start at least need, the
reference is strictly below need exactly at times strictly greater than the displayed
logarithmic decay clock. At the clock itself it equals need. -/
theorem strict_decay_clock {ν off start need t : ℝ}
    (hν : 0 < ν) (ho : off < need) (hs : need ≤ start) :
    referenceActivity ν off start t < need ↔
      Real.log ((start - off) / (need - off)) / ν < t := by
  have hd : 0 < need - off := sub_pos.mpr ho
  have hn : 0 < start - off := by linarith
  have he := Real.exp_pos (ν * t)
  have ha : referenceActivity ν off start t < need ↔
      (start - off) / (need - off) < Real.exp (ν * t) := by
    simp only [referenceActivity, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    constructor
    · intro h
      apply (div_lt_iff₀ hd).2
      have hm := (div_lt_iff₀ he).1
        (show (start - off) / Real.exp (ν * t) < need - off by linarith)
      nlinarith
    · intro h
      have hm := (div_lt_iff₀ hd).1 h
      have hdiv := (div_lt_iff₀ he).2
        (show start - off < (need - off) * Real.exp (ν * t) by nlinarith)
      linarith
  rw [ha, ← Real.log_lt_iff_lt_exp (div_pos hn hd), div_lt_iff₀ hν]
  rw [mul_comm t ν]

end
end MindFormal
