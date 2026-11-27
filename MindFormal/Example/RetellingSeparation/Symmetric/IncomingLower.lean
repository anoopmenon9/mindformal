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

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

/-- The complete inactive-column sum has only its original innovation
as a possible negative contribution. Positive prepared links are retained. -/
theorem rowRemainder_lower
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    -20*epsilon-100*innovationAllowance <
      rowRemainder s hs G hG use sourceQuery high ω t i := by
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k=0)
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht
  have hl : -(S.card:ℝ)*(2*innovationAllowance)*(101/100) ≤
      ∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k := by
    calc
      _ = ∑ k ∈ S, -(2*innovationAllowance)*(101/100) := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        have hrow := inactive_lower s hs G hG use sourceQuery high ω hb t ht i k
          (Finset.mem_filter.mp hk).2
        have h1 := mul_le_mul_of_nonneg_right hrow (hx k).1
        have h2 : -(2*innovationAllowance)*(101/100) ≤
            -(2*innovationAllowance)*(ℛ).x t k := mul_le_mul_of_nonpos_left (hx k).2.le
          (neg_nonpos.mpr (mul_nonneg (by norm_num) allowance_pos.le))
        linarith
  have hcard : (S.card:ℝ) ≤ 15 := by
    have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hc
  have hl' : -30*innovationAllowance*(101/100) ≤
      ∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k := by
    have hnonneg : 0 ≤ innovationAllowance := allowance_pos.le
    nlinarith
  have hprod (z : Contents) (hz : z=original ∨ z=replacement) :
      -(8*epsilon+3*innovationAllowance)*(101/100) ≤
        ((ℛ).W t i z-epsilon*(ℛ).W t i cue)*(ℛ).x t z := by
    have hrow := (abs_le.mp (residual_bound s hs G hG use sourceQuery high ω hb t ht i z hz)).1
    have h1 := mul_le_mul_of_nonneg_right hrow (hx z).1
    have h2 : -(8*epsilon+3*innovationAllowance)*(101/100) ≤
        -(8*epsilon+3*innovationAllowance)*(ℛ).x t z :=
      mul_le_mul_of_nonpos_left (hx z).2.le
      (neg_nonpos.mpr (show 0 ≤ 8*epsilon+3*innovationAllowance by
        positivity [epsilon_pos,allowance_pos]))
    linarith
  have hnum : -20*epsilon-100*innovationAllowance <
      -2*(8*epsilon+3*innovationAllowance)*(101/100)-
      30*innovationAllowance*(101/100) := by norm_num [epsilon,innovationAllowance]
  have hd := hprod original (Or.inl rfl)
  have hb' := hprod replacement (Or.inr rfl)
  unfold rowRemainder
  change _ < _+_+∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
