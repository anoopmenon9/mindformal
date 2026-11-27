import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionRelations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_core_event (i : Contents) (hi : i = event ∨ i = original ∨ i = replacement) :
    initialRelation i event=0 := by
  rcases hi with rfl | rfl | rfl <;>
    norm_num [initialRelation,event,original,replacement,cue,source,highOne,highTwo,lowOne,lowTwo]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem question_prediction_remainder
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (q i : Contents)
    (hi : i = event ∨ i = original ∨ i = replacement)
    (hsmall : ∀ k, background k → k ≠ q → (ℛ).x t k ≤ 16 * innovationAllowance) :
    |(∑ k,(ℛ).W t i k*(ℛ).x t k)-(ℛ).W t i q*(ℛ).x t q| < errorBudget/100 := by
  let f := fun k ↦ (ℛ).W t i k*(ℛ).x t k
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht
  have hp (k : Contents) (hkq : k≠q) :
      |f k| ≤ 25000*epsilon+200000*innovationAllowance := by
    dsimp only [f]
    rw [abs_mul,abs_of_nonneg (hx k).1]
    by_cases hkr : k=original ∨ k=replacement
    · have hw := receiver_relation_bound s hs G hG use sourceQuery high ω hb t ht i k hkr
      have hprod := mul_le_mul hw.le (hx k).2.le (hx k).1 (by positivity [epsilon_pos])
      nlinarith [epsilon_pos,allowance_pos]
    · by_cases hkc : k=cue
      · subst k
        have hw := cue_relation_bound s hs G hG use sourceQuery high ω hb t ht i
        have hs' := hsmall cue (by norm_num [background,cue,event,original,replacement]) hkq
        have hprod := mul_le_mul hw.le hs' (hx cue).1 (by norm_num : (0 : ℝ)≤11000)
        nlinarith [epsilon_pos,allowance_pos]
      · have hpk : preparedPresence k=0 := by simp [preparedPresence,hkc,hkr]
        have hw := inactive_bound s hs G hG use sourceQuery high ω hb t ht i k hpk
        by_cases hke : k=event
        · subst k
          rw [initial_core_event i hi,abs_zero,zero_add] at hw
          have hprod := mul_le_mul hw (hx event).2.le (hx event).1
            (by positivity [allowance_pos])
          nlinarith [epsilon_pos,allowance_pos]
        · have hbg : background k := ⟨hke,fun h ↦ hkr (Or.inl h),fun h ↦ hkr (Or.inr h)⟩
          have hs' := hsmall k hbg hkq
          have hinit := initialRelation_bound i k
          have hw' : |(ℛ).W t i k| ≤ 8+2*innovationAllowance := by linarith
          have hprod := mul_le_mul hw' hs' (hx k).1
            (by positivity [allowance_pos] : (0 : ℝ)≤8+2*innovationAllowance)
          have hb1 : innovationAllowance ≤ 1 := by norm_num [innovationAllowance,epsilon]
          nlinarith [epsilon_pos,allowance_pos]
  have hsplit : (∑ k,f k)=f q+∑ k,if k=q then 0 else f k := by
    calc
      _ = ∑ k,((if k=q then f k else 0)+(if k=q then 0 else f k)) := by
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp
      _ = _ := by simp [Finset.sum_add_distrib]
  change |(∑ k,f k)-f q| < _
  rw [hsplit,add_sub_cancel_left]
  calc
    _ ≤ ∑ k,|if k=q then 0 else f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Contents,(25000*epsilon+200000*innovationAllowance) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k=q
      · simp only [hk,ite_true,abs_zero]
        positivity [epsilon_pos,allowance_pos]
      · simpa only [hk,ite_false] using hp k hk
    _ < _ := by norm_num [epsilon,innovationAllowance,errorBudget]

theorem question_zero_row_prediction
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i = cue ∨ i = source) :
    |∑ k,(ℛ).W t i k*(ℛ).x t k| < errorBudget/100 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ)≤delay).trans ht.1,
      ht.2.trans (by norm_num [horizon])⟩
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t htH
  have hQ := zero_row_remainder s hs G hG use sourceQuery high ω hb t htH i
    (fun k ↦ initial_question_row i k hi)
  have hw := question_zero_row_cue s hs G hG use sourceQuery high ω hω hb t ht i hi
  let X := (ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement)
  have hX0 : 0 ≤ X := add_nonneg (hx cue).1
    (mul_nonneg epsilon_pos.le (add_nonneg (hx original).1 (hx replacement).1))
  have hX : X ≤ 102/100 := by
    have he : epsilon < (1/1000 : ℝ) := by norm_num [epsilon]
    dsimp only [X]
    nlinarith [(hx cue).2,(hx original).2,(hx replacement).2,epsilon_pos]
  have hp : |(ℛ).W t i cue*X| ≤ (errorBudget/1000)*(102/100) := by
    rw [abs_mul,abs_of_nonneg hX0]
    exact mul_le_mul hw.le hX hX0 (by norm_num [errorBudget,epsilon])
  rw [prediction_reduction]
  change |(ℛ).W t i cue*X+_| < _
  apply ((abs_add_le _ _).trans (add_le_add hp hQ)).trans_lt
  norm_num [errorBudget,epsilon,innovationAllowance]

end
end MindFormal.RetellingSeparation.Symmetric
