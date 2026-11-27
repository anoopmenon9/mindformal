import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayBackground
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_detail_prediction (x : Contents → ℝ) (i : Contents)
    (hi : i = event ∨ i = original ∨ i = replacement) (hx : 0 ≤ x source) :
    (∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k=0),
      |initialRelation i k| * x k) ≤ 8*x source := by
  rcases hi with rfl | rfl | rfl <;>
    norm_num [Finset.sum_filter,Fin.sum_univ_succ,initialRelation,preparedPresence,
      event,rival,cue,source,otherSource,original,replacement,primary,acknowledgement,
      promptOne,promptTwo,highOne,lowOne,highTwo,lowTwo,epsilon] <;>
    dsimp only [source] at hx <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem delay_background_activity
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents) (hi : background i) :
    (ℛ).x t i ≤ initialActivity i*Real.exp (-(ℛ).data.activity.ν*t)+8*innovationAllowance := by
  have hDH : delay < (horizon:ℝ) := by norm_num [delay,questionLength,epsilon,horizon]
  have he := zero_target_restart (ℛ) i (a:=0) le_rfl ht.1 allowance_pos.le
    (fun u hu ↦ delay_background_zero_target s hs G hG use sourceQuery high ω
      hω hb hH hD hq u ⟨hu.1.le,hu.2.trans ht.2⟩ i hi)
    (fun u hu ↦ hb u.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (ht.2.trans (hD.trans hDH).le))) _)
  rw [experiment_initial] at he
  change (ℛ).x t i ≤ initialActivity i*Real.exp (-(ℛ).data.activity.ν*(t-0))+
    8*innovationAllowance at he
  simpa only [sub_zero] using he

/-- The entire prediction of the event and detail rows is small during
the delay. Their large source and cue links multiply derived inactive
activities; the two active-presence columns remain in the estimate. -/
theorem delay_prediction_bill
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents)
    (hi : i = event ∨ i = original ∨ i = replacement) :
    |∑ k, (ℛ).W t i k*(ℛ).x t k| ≤ 50000*epsilon+100000*innovationAllowance := by
  have hDH : delay < (horizon:ℝ) := by norm_num [delay,questionLength,epsilon,horizon]
  have htH : t ∈ Icc (0:ℝ) horizon := ⟨ht.1,ht.2.trans (hD.trans hDH).le⟩
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t htH
  have hsmall (k : Contents) (hk : k=cue ∨ k=source) : (ℛ).x t k ≤ 8*innovationAllowance := by
    have hkbg : background k := by
      rcases hk with rfl | rfl <;> norm_num [background,cue,source,event,original,replacement]
    have hk0 : initialActivity k=0 := by
      rcases hk with rfl | rfl <;>
        norm_num [initialActivity,cue,source,event,original,replacement,acknowledgement]
    have he := delay_background_activity s hs G hG use sourceQuery high ω hω hb
      hH hD hq t ht k hkbg
    simpa only [hk0,zero_mul,zero_add] using he
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k=0)
  have hs' : |∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k| ≤
      64*innovationAllowance+30*innovationAllowance*(101/100) := by
    calc
      _ ≤ ∑ k ∈ S, |(ℛ).W t i k*(ℛ).x t k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, (|initialRelation i k|+2*innovationAllowance)*(ℛ).x t k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_of_nonneg (hx k).1]
        exact mul_le_mul_of_nonneg_right
          (inactive_bound s hs G hG use sourceQuery high ω hb t htH i k
            (Finset.mem_filter.mp hk).2) (hx k).1
      _ = (∑ k ∈ S, |initialRelation i k| * (ℛ).x t k)+
          ∑ k ∈ S, (2*innovationAllowance)*(ℛ).x t k := by
        simp only [add_mul,Finset.sum_add_distrib]
      _ ≤ 8*(ℛ).x t source+∑ _k ∈ S, (2*innovationAllowance)*(101/100) := by
        exact add_le_add (initial_detail_prediction ((ℛ).x t) i hi (hx source).1)
          (Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hx k).2.le
            (mul_nonneg (by norm_num) allowance_pos.le)))
      _ ≤ _ := by
        have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
        have hcr : (S.card:ℝ) ≤ 15 := by exact_mod_cast hc
        have hsx := hsmall source (Or.inr rfl)
        simp only [Finset.sum_const,nsmul_eq_mul]
        nlinarith [allowance_pos]
  have hcue : |(ℛ).W t i cue*(ℛ).x t cue| ≤ 11000*(8*innovationAllowance) := by
    rw [abs_mul,abs_of_nonneg (hx cue).1]
    exact mul_le_mul (cue_relation_bound s hs G hG use sourceQuery high ω hb t htH i).le
      (hsmall cue (Or.inl rfl)) (hx cue).1 (by norm_num)
  have hrec (z : Contents) (hz : z=original ∨ z=replacement) :
      |(ℛ).W t i z*(ℛ).x t z| ≤ 21000*epsilon*(101/100) := by
    rw [abs_mul,abs_of_nonneg (hx z).1]
    exact mul_le_mul (receiver_relation_bound s hs G hG use sourceQuery high ω hb t htH i z hz).le
      (hx z).2.le (hx z).1 (by positivity [epsilon_pos])
  rw [fullRow_sum]
  have htri := (abs_add_le
    ((ℛ).W t i cue*(ℛ).x t cue+(ℛ).W t i original*(ℛ).x t original+
      (ℛ).W t i replacement*(ℛ).x t replacement)
    (∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hnum : 11000*(8*innovationAllowance)+2*(21000*epsilon*(101/100))+
      (64*innovationAllowance+30*innovationAllowance*(101/100)) ≤
      50000*epsilon+100000*innovationAllowance := by
    nlinarith [epsilon_pos,allowance_pos]
  change |_+_+_+(∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k)| ≤ _
  linarith [hrec original (Or.inl rfl),hrec replacement (Or.inr rfl)]

theorem delay_prediction_small
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents)
    (hi : i = event ∨ i = original ∨ i = replacement) :
    |∑ k, (ℛ).W t i k*(ℛ).x t k| < errorBudget/100 := by
  exact (delay_prediction_bill s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hi).trans_lt
    (by norm_num [epsilon,innovationAllowance,errorBudget])

end
end MindFormal.RetellingSeparation.Symmetric
