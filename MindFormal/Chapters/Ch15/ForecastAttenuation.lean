import MindFormal.Chapters.Ch15.DistributionRead
import MindFormal.Chapters.Ch15.HeldExposure
set_option linter.style.header false
namespace MindFormal.Transactions
noncomputable section
open scoped BigOperators

/-- The source's remaining premium retains every separate decay rate. -/
def remainingPremium {A : Type*} [Fintype A] (amount rate : A → ℝ)
    (duration : ℝ) (count : ℕ) : ℝ :=
  ∑ a, amount a * Real.exp (-rate a * count * duration)

/-- IX4.3's exact step, without replacing the family of rates by one rate. -/
theorem remaining_premium_step {A : Type*} [Fintype A]
    (amount rate : A → ℝ) (duration : ℝ) (count : ℕ) :
    remainingPremium amount rate duration (count+1) -
      remainingPremium amount rate duration count =
    -∑ a, amount a * Real.exp (-rate a * count * duration) *
      (1-Real.exp (-rate a * duration)) := by
  unfold remainingPremium
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.cast_add, Nat.cast_one, show -rate a * ((count : ℝ)+1) * duration =
    -rate a * count * duration + -rate a * duration by ring, Real.exp_add]
  ring

/-- Positive calibrated contributions strictly shrink at each fresh exposure. -/
theorem remaining_premium_shrinks {A : Type*} [Fintype A]
    (amount rate : A → ℝ) {duration : ℝ} (hd : 0 < duration)
    (ha : ∀ a, 0 ≤ amount a) (hr : ∀ a, 0 < rate a)
    (hp : ∃ a, 0 < amount a) (count : ℕ) :
    0 ≤ remainingPremium amount rate duration count ∧
      remainingPremium amount rate duration (count+1) <
        remainingPremium amount rate duration count := by
  constructor
  · exact Finset.sum_nonneg (fun a _ ↦ mul_nonneg (ha a) (Real.exp_pos _).le)
  · rw [← sub_neg, remaining_premium_step]
    apply neg_neg_of_pos
    apply Finset.sum_pos'
    · intro a _
      exact mul_nonneg (mul_nonneg (ha a) (Real.exp_pos _).le)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr a])))
    · obtain ⟨a,hpa⟩ := hp
      refine ⟨a,Finset.mem_univ _,mul_pos (mul_pos hpa (Real.exp_pos _)) ?_⟩
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hr a]))

/-- IX4.1 keeps a changing money scale in the difference of two ratios. -/
theorem changing_money_scale {oldSum newSum oldSlope newSlope : ℝ}
    (ho : oldSlope ≠ 0) (hn : newSlope ≠ 0) :
    newSum/newSlope-oldSum/oldSlope =
      (oldSlope*(newSum-oldSum)-oldSum*(newSlope-oldSlope))/(oldSlope*newSlope) := by
  field_simp
  ring

end
end MindFormal.Transactions
