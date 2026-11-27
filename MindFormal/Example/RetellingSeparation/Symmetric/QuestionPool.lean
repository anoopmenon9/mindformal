import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionCore
set_option linter.style.header false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem sum_four (f : Contents → ℝ) (q : Contents) (hq : background q)
    (h : ∀ i, background i → i ≠ q → f i = 0) :
    ∑ i,f i=f event+f original+f replacement+f q := by
  calc
    _ = ∑ i,((if i=event then f event else 0)+(if i=original then f original else 0)+
        (if i=replacement then f replacement else 0)+(if i=q then f q else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : i=event
      · subst i
        have heq : event≠q := Ne.symm hq.1
        rw [ite_eq_right heq]
        norm_num [event,original,replacement]
      · by_cases hd : i=original
        · subst i
          have hdq : original≠q := Ne.symm hq.2.1
          rw [ite_eq_right hdq]
          norm_num [event,original,replacement]
        · by_cases hb : i=replacement
          · subst i
            have hbq : replacement≠q := Ne.symm hq.2.2
            rw [ite_eq_right hbq]
            norm_num [event,original,replacement]
          · by_cases hiq : i=q
            · subst i
              simp [he,hd,hb]
            · simp only [he,hd,hb,hiq,ite_false,zero_add]
              exact h i ⟨he,hd,hb⟩ hiq
    _ = _ := by simp [Finset.sum_add_distrib]

theorem question_cue_target_upper (J : Contents → ℝ) (q : Contents) (hq : background q)
    (h0 : ∀ i, 0 ≤ J i) (hz : ∀ i, background i → i ≠ q → J i = 0)
    (he : 21 ≤ J event) (hqJ : J q ≤ 10 + errorBudget) :
    normalizedTarget 1 (1/1000) J q ≤ 63/200 := by
  have hp : pool 1 J=1+J event+J original+J replacement+J q := by
    simp only [pool,sum_four J q hq hz]
    ring
  have hpos := pool_pos 1 J (by norm_num) h0
  have hE : errorBudget < (1/1000000 : ℝ) := by norm_num [errorBudget,epsilon]
  have hh : J q/pool 1 J ≤ 63/200 := by
    apply (div_le_iff₀ hpos).mpr
    rw [hp]
    linarith [h0 original,h0 replacement]
  exact max_le (by linarith) (by norm_num)

end
end MindFormal.RetellingSeparation.Symmetric
