import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def ratingMotor (i : Contents) : Prop :=
  i = highOne ∨ i = lowOne ∨ i = highTwo ∨ i = lowTwo

def motorPrompt (i : Contents) : Contents :=
  if i = highOne ∨ i = lowOne then promptOne else promptTwo

def motorBase (i : Contents) : Contents :=
  if i = highOne ∨ i = highTwo then event else rival

theorem ratingMotor_background {i : Contents} (hi : ratingMotor i) : background i := by
  rcases hi with rfl | rfl | rfl | rfl <;>
    norm_num [background,event,original,replacement,highOne,lowOne,highTwo,lowTwo]

theorem motorPrompt_zero_row (i : Contents) :
    background (motorPrompt i) ∧ ¬ratingMotor (motorPrompt i) := by
  unfold motorPrompt
  split_ifs <;> norm_num [background,ratingMotor,promptOne,promptTwo,
    event,original,replacement,highOne,lowOne,highTwo,lowTwo]

theorem initial_inactive_motor (x : Contents → ℝ) (i : Contents) (hi : ratingMotor i) :
    (∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k = 0),
      initialRelation i k*x k) = x (motorBase i)+3*x (motorPrompt i) := by
  rcases hi with rfl | rfl | rfl | rfl <;>
    norm_num [Finset.sum_filter,Fin.sum_univ_succ,initialRelation,preparedPresence,
      motorBase,motorPrompt,event,rival,cue,source,original,replacement,
      promptOne,promptTwo,highOne,lowOne,highTwo,lowTwo,epsilon]

theorem initial_inactive_nonmotor (x : Contents → ℝ) (i : Contents)
    (hi : background i) (hm : ¬ratingMotor i) :
    (∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k = 0),
      initialRelation i k*x k) = 0 := by
  fin_cases i <;> norm_num [background,event,original,replacement] at hi <;>
    norm_num [ratingMotor,highOne,lowOne,highTwo,lowTwo] at hm <;>
    norm_num [Finset.sum_filter,Fin.sum_univ_succ,initialRelation,preparedPresence,
      event,rival,cue,source,original,replacement,promptOne,promptTwo,
      highOne,lowOne,highTwo,lowTwo,epsilon]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

theorem background_prediction_envelope
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents)
    (hw : (ℛ).W t i cue ≤ 1 / 500) :
    (∑ k, (ℛ).W t i k*(ℛ).x t k) ≤
      (1/500)*(ℛ).x t cue+
        (∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k = 0),
          initialRelation i k*(ℛ).x t k)+10^5*epsilon := by
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k = 0)
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht
  have hs' : (∑ k ∈ S,(ℛ).W t i k*(ℛ).x t k) ≤
      (∑ k ∈ S,initialRelation i k*(ℛ).x t k)+30*innovationAllowance*(101/100) := by
    calc
      _ ≤ ∑ k ∈ S,(initialRelation i k+2*innovationAllowance)*(ℛ).x t k := by
        apply Finset.sum_le_sum
        intro k hk
        have hr := inactive_bound s hs G hG use sourceQuery high ω hb t ht i k
          (Finset.mem_filter.mp hk).2
        rw [abs_of_nonneg (initialRelation_nonnegative i k)] at hr
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hr) (hx k).1
      _ = (∑ k ∈ S,initialRelation i k*(ℛ).x t k)+
          ∑ k ∈ S,2*innovationAllowance*(ℛ).x t k := by
        simp only [add_mul,Finset.sum_add_distrib]
      _ ≤ _ := by
        apply add_le_add le_rfl
        calc
          _ ≤ ∑ _k ∈ S,2*innovationAllowance*(101/100) :=
            Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hx k).2.le
              (by positivity [allowance_pos]))
          _ ≤ _ := by
            have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
            have hcr : (S.card : ℝ) ≤ 15 := by exact_mod_cast hc
            simp only [Finset.sum_const,nsmul_eq_mul]
            nlinarith [allowance_pos]
  have hc := mul_le_mul_of_nonneg_right hw (hx cue).1
  have hrec (z : Contents) (hz : z = original ∨ z = replacement) :
      (ℛ).W t i z*(ℛ).x t z ≤ 21000*epsilon*(101/100) :=
    mul_le_mul ((le_abs_self _).trans
      (receiver_relation_bound s hs G hG use sourceQuery high ω hb t ht i z hz).le)
      (hx z).2.le (hx z).1 (by positivity [epsilon_pos])
  have hn : 2*(21000*epsilon*(101/100))+30*innovationAllowance*(101/100) < 10^5*epsilon := by
    norm_num [epsilon,innovationAllowance]
  rw [fullRow_sum]
  change _+_+_+(∑ k ∈ S,_) ≤ _+(∑ k ∈ S,_)+_
  linarith [hrec original (Or.inl rfl),hrec replacement (Or.inr rfl)]

end
end MindFormal.RetellingSeparation.Symmetric
