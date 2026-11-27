import MindFormal.Tools.A641Practice.Query

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section

/-- Strict failure has its own signed test; it is not inferred from the
negation of strict success. Equality is the settled bar contact. -/
theorem query_failure_test {U a g z α q : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : 0 ≤ z) (hα : 0 < α) (hθ : g+α < 1)
    (hq : 0 ≤ q) (he : q = a*max (z/(U+q)-g) 0) :
    max (q/(U+q)-g) 0 < α ↔
      a*max ((1-(g+α))*z/U-g) 0-(g+α)*U/(1-(g+α)) < 0 := by
  let star := (g+α)*U/(1-(g+α))
  have hs : 0 ≤ star := div_nonneg (mul_nonneg (by linarith) hU.le) (by linarith)
  have hd : 0 < U+q := by linarith
  have hbar : max (q/(U+q)-g) 0 < α ↔ q < star := by
    rw [max_lt_iff,and_iff_left hα]
    have ht : 0 < 1-(g+α) := by linarith
    dsimp only [star]
    rw [lt_div_iff₀ ht]
    have heq : q/(U+q)-g < α ↔ q/(U+q) < g+α := by constructor <;> intro h <;> linarith
    rw [heq,div_lt_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  have hstar : z/(U+star) = (1-(g+α))*z/U := by
    dsimp only [star]
    field_simp [hU.ne',(show 1-(g+α) ≠ 0 by linarith)]
    ring
  rw [hbar]
  change q < star ↔ a*max ((1-(g+α))*z/U-g) 0-star < 0
  constructor
  · intro h
    have ht := query_response_antitone (g := g) hU ha hz hq h.le
    rw [← he,hstar] at ht
    linarith
  · intro h
    by_contra hn
    have ht := query_response_antitone (g := g) hU ha hz hs (not_lt.mp hn)
    rw [← he,hstar] at ht
    linarith

theorem query_need_positive_branch {L z g θ J w : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hθ : θ < 1) (hJ : 0 < J) (hB : 0 < (1-θ)*z-g*(L+J*z)) :
    (0 < J*w*max ((1-θ)*z/(L+J*z)-g) 0-θ*(L+J*z)/(1-θ) ↔
      queryRequirement L z g θ J < w) ∧
    (J*w*max ((1-θ)*z/(L+J*z)-g) 0-θ*(L+J*z)/(1-θ) < 0 ↔
      w < queryRequirement L z g θ J) := by
  have hU : 0 < L+J*z := by positivity
  have hc : 0 < (1-θ)*z/(L+J*z)-g := by
    rw [sub_pos,lt_div_iff₀ hU]
    linarith
  have hJc : 0 < J*((1-θ)*z/(L+J*z)-g) := mul_pos hJ hc
  have he : (θ*(L+J*z)/(1-θ))/(J*((1-θ)*z/(L+J*z)-g))=
      queryRequirement L z g θ J := by
    dsimp only [queryRequirement]
    field_simp [hU.ne',(show 1-θ ≠ 0 by linarith),hJ.ne',hB.ne',hc.ne']
  rw [max_eq_left hc.le]
  constructor
  · rw [sub_pos,← he,div_lt_iff₀ hJc]
    constructor <;> intro h <;> nlinarith only [h]
  · rw [sub_neg,← he,lt_div_iff₀ hJc]
    constructor <;> intro h <;> nlinarith only [h]

theorem query_need_impossible {L z g θ J w : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hθ0 : 0 < θ) (hθ : θ < 1) (hJ : 0 < J)
    (hB : (1-θ)*z-g*(L+J*z) ≤ 0) :
    J*w*max ((1-θ)*z/(L+J*z)-g) 0-θ*(L+J*z)/(1-θ) < 0 := by
  have hU : 0 < L+J*z := by positivity
  have hc : (1-θ)*z/(L+J*z)-g ≤ 0 := by
    rw [sub_nonpos,div_le_iff₀ hU]
    linarith
  rw [max_eq_right hc,mul_zero,zero_sub]
  exact neg_lt_zero.mpr (div_pos (mul_pos hθ0 hU) (by linarith))

end
end MindFormal.A641Practice
