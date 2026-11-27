import MindFormal.Example.RetellingSeparation.CuePool
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set

theorem clipped_lead {a b c : ℝ} (ha : c ≤ a) (hab : c ≤ a - b) :
    c ≤ max a 0-max b 0 := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb]
    linarith [le_max_left a 0]
  · rw [max_eq_right (le_of_not_ge hb)]
    linarith [le_max_left a 0]

/-- Clipping either competitor at zero does not erase a normalized lead if
both the winner's absolute share and the difference have their stated margins. -/
theorem normalized_target_lead (J : Contents → ℝ) (i j : Contents) {P c : ℝ}
    (h0 : ∀ k, 0 ≤ J k) (hc : 0 ≤ c) (hp : pool 1 J ≤ P)
    (hw : (c + 1 / 1000) * P ≤ J i) (hd : c * P ≤ J i - J j) :
    c ≤ normalizedTarget 1 (1/1000) J i-normalizedTarget 1 (1/1000) J j := by
  have hpos := pool_pos 1 J (by norm_num) h0
  have hshare : c+1/1000 ≤ J i/pool 1 J := by
    apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left hp (by linarith)).trans hw
  have hgap : c ≤ J i/pool 1 J-J j/pool 1 J := by
    rw [← sub_div]
    apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left hp hc).trans hd
  unfold normalizedTarget
  by_cases hloser : 0 ≤ J j/pool 1 J-1/1000
  · rw [max_eq_left hloser]
    linarith [le_max_left (J i/pool 1 J-1/1000) 0]
  · rw [max_eq_right (le_of_not_ge hloser)]
    linarith [le_max_left (J i/pool 1 J-1/1000) 0]

theorem normalized_target_lower (J : Contents → ℝ) (i : Contents) {P c : ℝ}
    (h0 : ∀ k, 0 ≤ J k) (hc : 0 ≤ c + 1 / 1000) (hp : pool 1 J ≤ P)
    (hw : (c + 1 / 1000) * P ≤ J i) : c ≤ normalizedTarget 1 (1/1000) J i := by
  have hpos := pool_pos 1 J (by norm_num) h0
  have hshare : c+1/1000 ≤ J i/pool 1 J := by
    apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left hp hc).trans hw
  exact (by linarith : c ≤ J i/pool 1 J-1/1000).trans (le_max_left _ _)

end
end MindFormal.RetellingSeparation
