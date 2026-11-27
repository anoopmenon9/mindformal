import MindFormal.Tools.A695LearningValue.PriceStatistics

set_option linter.style.header false

namespace MindFormal.A695LearningValue.PriceStatistics
noncomputable section
open scoped BigOperators

/-- All clipping branches are explicit. Only the branch with two positive
targets uses the complete useful-support versus pool-load numerator. -/
theorem clipped_share_difference {P J dP dJ g : ℝ} (hP : 0 < P) (hP' : 0 < P + dP) :
    max ((J+dJ)/(P+dP)-g) 0-max (J/P-g) 0=
      if 0 < J/P-g then
        if 0 < (J+dJ)/(P+dP)-g then (P*dJ-J*dP)/(P*(P+dP)) else -(J/P-g)
      else max ((J+dJ)/(P+dP)-g) 0 := by
  split_ifs with h₀ h₁
  · rw [max_eq_left h₁.le,max_eq_left h₀.le]
    exact share_difference hP hP'
  · rw [max_eq_right (not_lt.mp h₁),max_eq_left h₀.le,zero_sub]
  · rw [max_eq_right (not_lt.mp h₀),sub_zero]

theorem positive_share_rises_iff {P J dP dJ g : ℝ} (hP : 0 < P) (hP' : 0 < P + dP)
    (h₀ : 0 < J / P - g) (h₁ : 0 < (J + dJ) / (P + dP) - g) :
    max (J/P-g) 0 < max ((J+dJ)/(P+dP)-g) 0 ↔ J*dP < P*dJ := by
  rw [max_eq_left h₀.le,max_eq_left h₁.le,← sub_pos,share_difference hP hP',
    div_pos_iff_of_pos_right (mul_pos hP hP'),sub_pos]

theorem evaluated_pool_changes :
    ((1/5:ℝ)-1/10=1/10) ∧
      (((1/5:ℝ)+1/5)/(1+3/10)-1/10=27/130) ∧
      ((1/5:ℝ)/(1+3/10)-1/10=7/130) := by norm_num

theorem excess_repeated {L : Type*} [Fintype L] (p q : Law L) :
    excess p q=distinction p q-(distinction p p+distinction q q)/2 := by
  unfold excess distinction dot
  have hs : (∑ i,(p.mass i-q.mass i)^2)=
      (∑ i,p.mass i*p.mass i)-2*(∑ i,p.mass i*q.mass i)+(∑ i,q.mass i*q.mass i) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [hs]
  ring

end
end MindFormal.A695LearningValue.PriceStatistics
