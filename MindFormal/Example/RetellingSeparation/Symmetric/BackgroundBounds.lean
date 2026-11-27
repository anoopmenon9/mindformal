import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.TargetRead
import MindFormal.Example.RetellingSeparation.Symmetric.OuterRelations
import MindFormal.Example.RetellingSeparation.Symmetric.SourceDynamics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def background (i : Contents) : Prop := i ≠ event ∧ i ≠ original ∧ i ≠ replacement

theorem initial_background_prediction (x : Contents → ℝ) (i : Contents)
    (hi : background i) (ho : x event ≤ 999 / 1000 + 2 * innovationAllowance)
    (hr : x rival ≤ 8 * innovationAllowance)
    (hp : x promptOne ≤ 8 * innovationAllowance)
    (hp' : x promptTwo ≤ 8 * innovationAllowance) :
    (∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k=0),
      initialRelation i k*x k) ≤ 999/1000+26*innovationAllowance := by
  have hb : 6*innovationAllowance < (999/1000:ℝ) := by norm_num [innovationAllowance,epsilon]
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
local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

/-- Full incoming prediction in an inactive background row. The event
column of the high-rating motors is included at its actual sharp cap. -/
theorem background_prediction_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) (hi : background i)
    (hsmall : ∀ k, k = cue ∨ k = rival ∨ k = promptOne ∨ k = promptTwo →
      (ℛ).x t k ≤ 8 * innovationAllowance) :
    (∑ k, (ℛ).W t i k*(ℛ).x t k) < 999/1000+errorBudget := by
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k=0)
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht
  have hs' : (∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k) ≤
      999/1000+26*innovationAllowance+30*innovationAllowance*(101/100) := by
    calc
      _ ≤ ∑ k ∈ S, (initialRelation i k+2*innovationAllowance)*(ℛ).x t k := by
        apply Finset.sum_le_sum
        intro k hk
        have hr := inactive_bound s hs G hG use sourceQuery high ω hb t ht i k
          (Finset.mem_filter.mp hk).2
        rw [abs_of_nonneg (initialRelation_nonnegative i k)] at hr
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hr) (hx k).1
      _ = (∑ k ∈ S, initialRelation i k*(ℛ).x t k)+
          ∑ k ∈ S, (2*innovationAllowance)*(ℛ).x t k := by
        simp only [add_mul,Finset.sum_add_distrib]
      _ ≤ (999/1000+26*innovationAllowance)+∑ _k ∈ S, (2*innovationAllowance)*(101/100) := by
        apply add_le_add
        · exact initial_background_prediction ((ℛ).x t) i hi
            (activity_sharp_cap s hs G hG use sourceQuery high ω hb t ht event)
            (hsmall rival (Or.inr (Or.inl rfl)))
            (hsmall promptOne (Or.inr (Or.inr (Or.inl rfl))))
            (hsmall promptTwo (Or.inr (Or.inr (Or.inr rfl))))
        · exact Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hx k).2.le
            (mul_nonneg (by norm_num) allowance_pos.le))
      _ ≤ _ := by
        have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
        have hcr : (S.card:ℝ) ≤ 15 := by exact_mod_cast hc
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [allowance_pos]
  have hcue : (ℛ).W t i cue*(ℛ).x t cue ≤ 11000*(8*innovationAllowance) := by
    have hw := (le_abs_self _).trans (cue_relation_bound s hs G hG use sourceQuery high ω hb t ht
      i).le
    exact mul_le_mul hw (hsmall cue (Or.inl rfl)) (hx cue).1 (by norm_num)
  have hrec (z : Contents) (hz : z=original ∨ z=replacement) :
      (ℛ).W t i z*(ℛ).x t z ≤ 21000*epsilon*(101/100) := by
    exact mul_le_mul ((le_abs_self _).trans
      (receiver_relation_bound s hs G hG use sourceQuery high ω hb t ht i z hz).le)
      (hx z).2.le (hx z).1 (by positivity [epsilon_pos])
  rw [fullRow_sum]
  have hd := hrec original (Or.inl rfl)
  have hb' := hrec replacement (Or.inr rfl)
  have hnum : 11000*(8*innovationAllowance)+2*(21000*epsilon*(101/100))+
      (26*innovationAllowance+30*innovationAllowance*(101/100)) < errorBudget := by
    norm_num [epsilon,innovationAllowance,errorBudget]
  change _+_+_+(∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k) < _
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
