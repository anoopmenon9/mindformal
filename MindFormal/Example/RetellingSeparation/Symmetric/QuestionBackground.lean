import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionRaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_query_background_prediction (x : Contents → ℝ) (i : Contents)
    (hi : background i) (ho : x event ≤ 999 / 1000 + 2 * innovationAllowance)
    (hr : x rival ≤ 16 * innovationAllowance)
    (hp : x promptOne ≤ 16 * innovationAllowance)
    (hp' : x promptTwo ≤ 16 * innovationAllowance) :
    (∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k=0),
      initialRelation i k*x k) ≤ 999/1000+52*innovationAllowance := by
  have hb : 12*innovationAllowance < (999/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  have hb0 := allowance_pos.le
  dsimp only [event,rival,promptOne,promptTwo] at ho hr hp hp'
  fin_cases i <;>
    norm_num [background,event,original,replacement] at hi <;>
    norm_num [Finset.sum_filter,Fin.sum_univ_succ,initialRelation,preparedPresence,
      event,rival,cue,source,otherSource,original,replacement,primary,acknowledgement,
      promptOne,promptTwo,highOne,lowOne,highTwo,lowTwo,epsilon] <;>
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem question_background_prediction
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : background i)
    (hc : (ℛ).x t cue ≤ 8 / 25)
    (hsmall : ∀ k, k = rival ∨ k = promptOne ∨ k = promptTwo →
      (ℛ).x t k ≤ 16 * innovationAllowance) :
    (∑ k,(ℛ).W t i k*(ℛ).x t k) < 9997/10000 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ)≤delay).trans ht.1,
      ht.2.trans (by norm_num [horizon])⟩
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k=0)
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t htH
  have hs' : (∑ k ∈ S,(ℛ).W t i k*(ℛ).x t k) ≤
      999/1000+52*innovationAllowance+30*innovationAllowance*(101/100) := by
    calc
      _ ≤ ∑ k ∈ S,(initialRelation i k+2*innovationAllowance)*(ℛ).x t k := by
        apply Finset.sum_le_sum
        intro k hk
        have hw := inactive_bound s hs G hG use sourceQuery high ω hb t htH i k
          (Finset.mem_filter.mp hk).2
        rw [abs_of_nonneg (initialRelation_nonnegative i k)] at hw
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hw) (hx k).1
      _ = (∑ k ∈ S,initialRelation i k*(ℛ).x t k)+
          ∑ k ∈ S,(2*innovationAllowance)*(ℛ).x t k := by
        simp only [add_mul,Finset.sum_add_distrib]
      _ ≤ (999/1000+52*innovationAllowance)+
          ∑ _k ∈ S,(2*innovationAllowance)*(101/100) := by
        apply add_le_add
        · exact initial_query_background_prediction ((ℛ).x t) i hi
            (activity_sharp_cap s hs G hG use sourceQuery high ω hb t htH event)
            (hsmall rival (Or.inl rfl)) (hsmall promptOne (Or.inr (Or.inl rfl)))
            (hsmall promptTwo (Or.inr (Or.inr rfl)))
        · exact Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hx k).2.le
            (by positivity [allowance_pos]))
      _ ≤ _ := by
        have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
        have hcr : (S.card : ℝ) ≤ 15 := by exact_mod_cast hc
        simp only [Finset.sum_const,nsmul_eq_mul]
        nlinarith [allowance_pos]
  have hcue : (ℛ).W t i cue*(ℛ).x t cue ≤ (21/10000)*(8/25) :=
    mul_le_mul (question_background_cue_upper s hs G hG use sourceQuery high ω hω hb t ht i hi).le
      hc (hx cue).1 (by norm_num)
  have hrec (z : Contents) (hz : z=original ∨ z=replacement) :
      (ℛ).W t i z*(ℛ).x t z ≤ 21000*epsilon*(101/100) :=
    mul_le_mul ((le_abs_self _).trans
      (receiver_relation_bound s hs G hG use sourceQuery high ω hb t htH i z hz).le)
      (hx z).2.le (hx z).1 (by positivity [epsilon_pos])
  rw [fullRow_sum]
  have hd := hrec original (Or.inl rfl)
  have hbb := hrec replacement (Or.inr rfl)
  have hnum : 999/1000+52*innovationAllowance+30*innovationAllowance*(101/100)+
      (21/10000)*(8/25)+2*(21000*epsilon*(101/100)) < (9997/10000 : ℝ) := by
    norm_num [epsilon,innovationAllowance]
  change _+_+_+(∑ k ∈ S,_) < _
  linarith

theorem question_off_background_raw
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : background i)
    (hiq : i ≠ questionCue sourceQuery) (hc : (ℛ).x t cue ≤ 8 / 25)
    (hsmall : ∀ k, k = rival ∨ k = promptOne ∨ k = promptTwo →
      (ℛ).x t k ≤ 16 * innovationAllowance) :
    questionRaw s hs G hG use sourceQuery high ω t i < 0 := by
  have hu : questionInput sourceQuery high t i=
      if i=primary then (level high+t/100)/10^6 else 0 := by
    simp [questionInput,hi.1,hiq]
  have hp := question_background_prediction s hs G hG use sourceQuery high ω hω hb t ht i hi hc
    hsmall
  have hd := background_drive_bound s hs G hG use sourceQuery high ω t
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ)≤delay).trans ht.1,
      ht.2.trans (by norm_num [horizon])⟩ i
  unfold questionRaw
  rw [hu,ite_eq_right hi.1]
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
