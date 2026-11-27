import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.Washout
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundRetention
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
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem background_reading_prediction
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (102 : ℝ) horizon) (i : Contents) (hi : background i) :
    |(∑ k,(ℛ).W t i k*(ℛ).x t k)-
      (∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k = 0),
        initialRelation i k*(ℛ).x t k)| < errorBudget/2 := by
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k = 0)
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [ht.1],ht.2⟩
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht0
  have hs' : |∑ k ∈ S,((ℛ).W t i k-initialRelation i k)*(ℛ).x t k| ≤
      15*(errorBudget/100)*(101/100) := by
    calc
      _ ≤ ∑ k ∈ S,|((ℛ).W t i k-initialRelation i k)*(ℛ).x t k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ S,(errorBudget/100)*(101/100) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_of_nonneg (hx k).1]
        exact mul_le_mul (background_inactive_preserved s hs G hG use sourceQuery high ω hω hb ht0
          (fun u hui j ↦ hfocus u ⟨hui.1,hui.2.trans ht.2⟩ j) i hi k
          (Finset.mem_filter.mp hk).2).le (hx k).2.le (hx k).1
          (by norm_num [errorBudget,epsilon])
      _ ≤ _ := by
        have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
        have hcr : (S.card : ℝ) ≤ 15 := by exact_mod_cast hc
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hn : 0 ≤ (errorBudget/100)*(101/100) := by norm_num [errorBudget,epsilon]
        nlinarith
  have hc := (old_cues_after_washout s hs G hG use sourceQuery high ω hω hb hu t ht).1
  have hcue : |(ℛ).W t i cue*(ℛ).x t cue| ≤ 20000*(5*innovationAllowance) := by
    rw [abs_mul,abs_of_nonneg (hx cue).1]
    exact mul_le_mul (all_relations_bound s hs G hG use sourceQuery high ω hb t ht0 i cue).le
      hc (hx cue).1 (by norm_num)
  have hrec (z : Contents) (hz : z = original ∨ z = replacement) :
      |(ℛ).W t i z*(ℛ).x t z| ≤ 21000*epsilon*(101/100) := by
    rw [abs_mul,abs_of_nonneg (hx z).1]
    exact mul_le_mul (receiver_relation_bound s hs G hG use sourceQuery high ω hb t ht0 i z hz).le
      (hx z).2.le (hx z).1 (by positivity [epsilon_pos])
  have heq : (∑ k,(ℛ).W t i k*(ℛ).x t k)-
      (∑ k ∈ S,initialRelation i k*(ℛ).x t k) =
      ((ℛ).W t i cue*(ℛ).x t cue+(ℛ).W t i original*(ℛ).x t original+
        (ℛ).W t i replacement*(ℛ).x t replacement)+
        ∑ k ∈ S,((ℛ).W t i k-initialRelation i k)*(ℛ).x t k := by
    rw [fullRow_sum]
    simp only [sub_mul,Finset.sum_sub_distrib]
    dsimp only [S]
    ring
  change |(∑ k,(ℛ).W t i k*(ℛ).x t k)-(∑ k ∈ S,_)| < _
  rw [heq]
  have htri := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hcue (hrec original (Or.inl rfl)))) (hrec replacement (Or.inr rfl)))) hs')
  have hn : 20000*(5*innovationAllowance)+2*(21000*epsilon*(101/100))+
      15*(errorBudget/100)*(101/100) < errorBudget/2 := by
    norm_num [errorBudget,epsilon,innovationAllowance]
  exact htri.trans_lt (by linarith)

theorem core_reading_prediction
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (102 : ℝ) horizon) (i : Contents)
    (hi : i = event ∨ i = original ∨ i = replacement) :
    |∑ k,(ℛ).W t i k*(ℛ).x t k| < errorBudget/100 := by
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [ht.1],ht.2⟩
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht0
  have hc := old_cues_after_washout s hs G hG use sourceQuery high ω hω hb hu t ht
  have hX : |(ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement)| ≤
      5*innovationAllowance+epsilon*(202/100) := by
    rw [abs_of_nonneg (by positivity [epsilon_pos,(hx cue).1,(hx original).1,(hx replacement).1])]
    nlinarith [hc.1,(hx original).2,(hx replacement).2,epsilon_pos]
  have hp := mul_le_mul (all_relations_bound s hs G hG use sourceQuery high ω hb t ht0 i cue).le
    hX (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 20000)
  have hQ := core_remainder_bound s hs G hG use sourceQuery high ω hb t ht0 i hi
  have hp' : |(ℛ).W t i cue*((ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement))| ≤
      20000*(5*innovationAllowance+epsilon*(202/100)) := by
    rw [abs_mul]
    exact hp
  rw [prediction_reduction]
  have htri := (abs_add_le _ _).trans (add_le_add hp' hQ)
  have hn : 20000*(5*innovationAllowance+epsilon*(202/100))+
      8*(5*innovationAllowance)+20*epsilon+100*innovationAllowance < errorBudget/100 := by
    norm_num [errorBudget,epsilon,innovationAllowance]
  exact htri.trans_lt (by linarith [hc.2])

end
end MindFormal.RetellingSeparation.Symmetric
