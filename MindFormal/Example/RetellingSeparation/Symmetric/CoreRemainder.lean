import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.SourceDynamics
import MindFormal.Example.RetellingSeparation.Symmetric.OuterRelations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_core_inactive_sum (x : Contents → ℝ) (hx : 0 ≤ x source)
    (i : Contents) (hi : i = event ∨ i = original ∨ i = replacement) :
    (∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k = 0),
      initialRelation i k*x k) ≤ 8*x source := by
  dsimp only [source] at hx
  rcases hi with rfl | rfl | rfl <;>
    norm_num [Finset.sum_filter,Fin.sum_univ_succ,initialRelation,preparedPresence,
      event,rival,cue,source,original,replacement,promptOne,promptTwo,
      highOne,lowOne,highTwo,lowTwo,epsilon] <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

/-- Only the prepared source link can contribute a macroscopic inactive
column to a core row. Every other signed term keeps its original noise bill. -/
theorem core_remainder_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents)
    (hi : i = event ∨ i = original ∨ i = replacement) :
    |rowRemainder s hs G hG use sourceQuery high ω t i| ≤
      8*(ℛ).x t source+20*epsilon+100*innovationAllowance := by
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k = 0)
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht
  have hs' : |∑ k ∈ S,(ℛ).W t i k*(ℛ).x t k| ≤
      8*(ℛ).x t source+30*innovationAllowance*(101/100) := by
    calc
      _ ≤ ∑ k ∈ S,|(ℛ).W t i k*(ℛ).x t k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S,(initialRelation i k+2*innovationAllowance)*(ℛ).x t k := by
        apply Finset.sum_le_sum
        intro k hk
        have hr := inactive_bound s hs G hG use sourceQuery high ω hb t ht i k
          (Finset.mem_filter.mp hk).2
        rw [abs_of_nonneg (initialRelation_nonnegative i k)] at hr
        rw [abs_mul,abs_of_nonneg (hx k).1]
        exact mul_le_mul_of_nonneg_right hr (hx k).1
      _ = (∑ k ∈ S,initialRelation i k*(ℛ).x t k)+
          ∑ k ∈ S,2*innovationAllowance*(ℛ).x t k := by
        simp only [add_mul,Finset.sum_add_distrib]
      _ ≤ _ := by
        apply add_le_add (initial_core_inactive_sum ((ℛ).x t) (hx source).1 i hi)
        calc
          _ ≤ ∑ _k ∈ S,2*innovationAllowance*(101/100) :=
            Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hx k).2.le
              (by positivity [allowance_pos]))
          _ ≤ _ := by
            have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
            have hcr : (S.card : ℝ) ≤ 15 := by exact_mod_cast hc
            simp only [Finset.sum_const,nsmul_eq_mul]
            nlinarith [allowance_pos]
  have hp (z : Contents) (hz : z = original ∨ z = replacement) :
      |((ℛ).W t i z-epsilon*(ℛ).W t i cue)*(ℛ).x t z| ≤
        (8*epsilon+3*innovationAllowance)*(101/100) := by
    rw [abs_mul,abs_of_nonneg (hx z).1]
    exact mul_le_mul (residual_bound s hs G hG use sourceQuery high ω hb t ht i z hz)
      (hx z).2.le (hx z).1 (by positivity [epsilon_pos,allowance_pos])
  have hn : 2*((8*epsilon+3*innovationAllowance)*(101/100))+
      30*innovationAllowance*(101/100) ≤ 20*epsilon+100*innovationAllowance := by
    norm_num [epsilon,innovationAllowance]
  unfold rowRemainder
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hp original (Or.inl rfl))
      (hp replacement (Or.inr rfl)))) hs')).trans (by linarith)

end
end MindFormal.RetellingSeparation.Symmetric
