import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundBounds
set_option linter.style.header false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem sum_three (f : Contents → ℝ) (h : ∀ i, background i → f i = 0) :
    ∑ i, f i=f event+f original+f replacement := by
  calc
    _ = ∑ i, ((if i=event then f event else 0)+(if i=original then f original else 0)+
        (if i=replacement then f replacement else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : i=event
      · subst i; norm_num [event,original,replacement]
      · by_cases hd : i=original
        · subst i; norm_num [he,event,original,replacement]
        · by_cases hb : i=replacement
          · subst i; norm_num [he,hd,event,original,replacement]
          · simp only [ite_eq_right he,ite_eq_right hd,ite_eq_right hb,zero_add]
            exact h i ⟨he,hd,hb⟩
    _ = _ := by simp [Finset.sum_add_distrib]

theorem delay_pool (J : Contents → ℝ) (h0 : ∀ i, 0 ≤ J i)
    (hbg : ∀ i, background i → J i = 0)
    (he : |J event - 421 / 20| < errorBudget)
    (hd : J original + J replacement ≤ 4 + errorBudget) :
    22 < pool 1 J ∧ pool 1 J < 27 ∧
      4/5 ≤ normalizedTarget 1 (1/1000) J event := by
  have hp : pool 1 J=1+J event+J original+J replacement := by
    simp only [pool,sum_three J hbg]
    ring
  have he' := abs_lt.mp he
  have hsmall : errorBudget < (1/1000000:ℝ) := by norm_num [errorBudget,epsilon]
  have hnum0 := h0 original
  have hnum1 := h0 replacement
  have hpos : 0 < pool 1 J := pool_pos 1 J (by norm_num) h0
  have hshare : 801/1000 ≤ J event/pool 1 J := by
    apply (le_div_iff₀ hpos).mpr
    rw [hp]
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [hp]; linarith
  · rw [hp]; linarith
  · unfold normalizedTarget
    exact (show (4/5:ℝ) ≤ J event/pool 1 J-1/1000 by linarith).trans (le_max_left _ _)

theorem delay_used_target (J : Contents → ℝ) (h0 : ∀ i, 0 ≤ J i)
    (hbg : ∀ i, background i → J i = 0)
    (he : |J event - 421 / 20| < errorBudget)
    (hd : J original + J replacement ≤ 4 + errorBudget)
    (i : Contents) (hi : i = original ∨ i = replacement) (hu : |J i - 4| < errorBudget) :
    3/20 ≤ normalizedTarget 1 (1/1000) J i ∧
      normalizedTarget 1 (1/1000) J i ≤ 4/25 := by
  have hp : pool 1 J=1+J event+J original+J replacement := by
    simp only [pool,sum_three J hbg]
    ring
  have he' := abs_lt.mp he
  have hu' := abs_lt.mp hu
  have hsmall : errorBudget < (1/1000000:ℝ) := by norm_num [errorBudget,epsilon]
  have hpos : 0 < pool 1 J := pool_pos 1 J (by norm_num) h0
  have hbelow : 1+J event+J i ≤ pool 1 J := by
    rcases hi with rfl | rfl <;> rw [hp] <;> linarith [h0 original,h0 replacement]
  have habove : pool 1 J ≤ 521/20+2*errorBudget := by rw [hp]; linarith
  have hlo : 151/1000 ≤ J i/pool 1 J := by
    apply (le_div_iff₀ hpos).mpr
    linarith
  have hhi : J i/pool 1 J ≤ 161/1000 := by
    apply (div_le_iff₀ hpos).mpr
    linarith
  constructor
  · unfold normalizedTarget
    exact (show (3/20:ℝ) ≤ J i/pool 1 J-1/1000 by linarith).trans (le_max_left _ _)
  · exact max_le (by linarith) (by norm_num)

end
end MindFormal.RetellingSeparation.Symmetric
