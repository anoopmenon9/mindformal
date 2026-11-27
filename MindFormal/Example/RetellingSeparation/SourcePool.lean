import MindFormal.Example.RetellingSeparation.TargetLead
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set

theorem source_pool_estimates (J : Contents → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (8 / 25))
    (h0 : ∀ i, 0 ≤ J i) (hbg : ∀ i, background i → i ≠ source → J i = 0)
    (hq : 9 - errorBudget ≤ J source ∧ J source ≤ 10 + errorBudget)
    (he : 21 ≤ J event ∧ J event ≤ 211 / 10)
    (hd : J original ≤ (81 / 10) * z + errorBudget)
    (hb : J replacement ≤ (61 / 10) * z + errorBudget) :
    pool 1 J < 37 ∧ 6/25 ≤ normalizedTarget 1 (1/1000) J source ∧
      14/25 ≤ normalizedTarget 1 (1/1000) J event ∧
      ∀ i, i=original ∨ i=replacement → normalizedTarget 1 (1/1000) J i ≤ 1/10 := by
  have hp : pool 1 J=1+J event+J original+J replacement+J source := by
    simp only [pool,sum_four J source (by norm_num [background,source,event,original,replacement])
      hbg]
    ring
  have hE : errorBudget < (1/1000000 : ℝ) := by norm_num [errorBudget,epsilon]
  have hpool : pool 1 J < 37 := by rw [hp]; linarith [hz.2]
  refine ⟨hpool,normalized_target_lower J source (c:=6/25) h0 (by norm_num) hpool.le (by linarith
    [hq.1]),
    normalized_target_lower J event (c:=14/25) h0 (by norm_num) hpool.le (by linarith [he.1]),?_⟩
  intro i hi
  have hJi : J i ≤ (81/10)*z+errorBudget := by
    rcases hi with rfl | rfl
    · exact hd
    · linarith [hz.1]
  have hpos := pool_pos 1 J (by norm_num) h0
  have hshare : J i/pool 1 J ≤ 1/10 := by
    apply (div_le_iff₀ hpos).mpr
    rw [hp]
    linarith [hz.2,he.1,hq.1,h0 original,h0 replacement]
  exact max_le (by linarith) (by norm_num)

end
end MindFormal.RetellingSeparation
