import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionPool
set_option linter.style.header false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem cue_pool_estimates (J : Contents → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (8 / 25))
    (h0 : ∀ i, 0 ≤ J i)
    (hbg : ∀ i, background i → i ≠ cue → J i = 0)
    (hq : 9 - errorBudget ≤ J cue ∧ J cue ≤ 10 + errorBudget)
    (he : 21 + (209 / 10) * z ≤ J event ∧ J event ≤ 211 / 10 + (321 / 10) * z)
    (hd : J original + J replacement ≤ (261 / 5) * z + 2 * errorBudget) :
    pool 1 J < 62 ∧
      18/125 ≤ normalizedTarget 1 (1/1000) J cue ∧
      12/25 ≤ normalizedTarget 1 (1/1000) J event := by
  have hp : pool 1 J=1+J event+J original+J replacement+J cue := by
    simp only [pool,sum_four J cue (by norm_num [background,cue,event,original,replacement]) hbg]
    ring
  have hE : 0 < errorBudget ∧ errorBudget < (1/1000000 : ℝ) := by
    norm_num [errorBudget,epsilon]
  have hpos := pool_pos 1 J (by norm_num) h0
  have hpool : pool 1 J < 62 := by
    rw [hp]
    linarith [hz.2]
  have hcshare : 29/200 ≤ J cue/pool 1 J := by
    apply (le_div_iff₀ hpos).mpr
    linarith
  have heshare : 481/1000 ≤ J event/pool 1 J := by
    apply (le_div_iff₀ hpos).mpr
    rw [hp]
    linarith [hz.2]
  refine ⟨hpool,?_,?_⟩
  · exact (by linarith : (18/125 : ℝ) ≤ J cue/pool 1 J-1/1000).trans (le_max_left _ _)
  · exact (by linarith : (12/25 : ℝ) ≤ J event/pool 1 J-1/1000).trans (le_max_left _ _)

theorem cue_detail_target_upper (J : Contents → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (8 / 25))
    (h0 : ∀ i, 0 ≤ J i)
    (hbg : ∀ i, background i → i ≠ cue → J i = 0)
    (hq : 9 - errorBudget ≤ J cue) (he : 21 ≤ J event)
    (i : Contents) (hi : i = original ∨ i = replacement)
    (hd : J i ≤ (381 / 10) * z + errorBudget) :
    normalizedTarget 1 (1/1000) J i ≤ 3/10 := by
  have hp : pool 1 J=1+J event+J original+J replacement+J cue := by
    simp only [pool,sum_four J cue (by norm_num [background,cue,event,original,replacement]) hbg]
    ring
  have hpos := pool_pos 1 J (by norm_num) h0
  have hE : errorBudget < (1/1000000 : ℝ) := by norm_num [errorBudget,epsilon]
  have hJi : J i ≤ 13 := by linarith [hz.2]
  have hbelow : 1+J event+J i+J cue ≤ pool 1 J := by
    rcases hi with rfl | rfl <;> rw [hp] <;> linarith [h0 original,h0 replacement]
  have hshare : J i/pool 1 J ≤ 3/10 := by
    apply (div_le_iff₀ hpos).mpr
    linarith
  exact max_le (by linarith) (by norm_num)

end
end MindFormal.RetellingSeparation.Symmetric
