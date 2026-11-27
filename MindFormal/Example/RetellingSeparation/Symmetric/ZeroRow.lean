import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayWriting
import MindFormal.Tools.RetellingSeparation.NoisyComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_question_row (i k : Contents) (hi : i = cue ∨ i = source) :
    initialRelation i k=0 := by
  rcases hi with rfl | rfl <;>
    simp [initialRelation,cue,source,event,original,replacement,
      highOne,lowOne,highTwo,lowTwo]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "Q" => rowRemainder s hs G hG use sourceQuery high ω

theorem zero_row_remainder
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents)
    (hi : ∀ k, initialRelation i k = 0) : |Q t i| ≤ 20*epsilon+100*innovationAllowance := by
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k=0)
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht
  have hsum : |∑ k ∈ S,(ℛ).W t i k*(ℛ).x t k| ≤ 30*innovationAllowance*(101/100) := by
    calc
      _ ≤ ∑ k ∈ S,|(ℛ).W t i k*(ℛ).x t k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ S,(2*innovationAllowance)*(101/100) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_of_nonneg (hx k).1]
        have hw := inactive_bound s hs G hG use sourceQuery high ω hb t ht i k
          (Finset.mem_filter.mp hk).2
        rw [hi k,abs_zero,zero_add] at hw
        exact mul_le_mul hw (hx k).2.le (hx k).1 (by positivity [allowance_pos])
      _ ≤ _ := by
        have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
        have hcr : (S.card : ℝ) ≤ 15 := by exact_mod_cast hc
        simp only [Finset.sum_const,nsmul_eq_mul]
        nlinarith [allowance_pos]
  have hp (z : Contents) (hz : z=original ∨ z=replacement) :
      |((ℛ).W t i z-epsilon*(ℛ).W t i cue)*(ℛ).x t z| ≤
        (8*epsilon+3*innovationAllowance)*(101/100) := by
    rw [abs_mul,abs_of_nonneg (hx z).1]
    exact mul_le_mul (residual_bound s hs G hG use sourceQuery high ω hb t ht i z hz)
      (hx z).2.le (hx z).1 (by positivity [epsilon_pos,allowance_pos])
  have htri := (abs_add_le
    (((ℛ).W t i original-epsilon*(ℛ).W t i cue)*(ℛ).x t original+
      ((ℛ).W t i replacement-epsilon*(ℛ).W t i cue)*(ℛ).x t replacement)
    (∑ k ∈ S,(ℛ).W t i k*(ℛ).x t k)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
  unfold rowRemainder
  change |(_+_)+∑ k ∈ S,(ℛ).W t i k*(ℛ).x t k| ≤ _
  nlinarith [hp original (Or.inl rfl),hp replacement (Or.inr rfl),epsilon_pos,allowance_pos]

theorem delay_question_cue_small
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents) (hi : i = cue ∨ i = source) :
    |(ℛ).W t i cue| ≤ errorBudget/10000 := by
  have hib : background i := by
    rcases hi with rfl | rfl <;> norm_num [background,cue,source,event,original,replacement]
  have hi0 : initialActivity i=0 := by
    rcases hi with rfl | rfl <;>
      norm_num [initialActivity,cue,source,event,original,replacement,acknowledgement]
  have hc : Continuous (fun u ↦ |(ℛ).W u i cue|) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  apply closed_prefix_le hc hD0 (fun r hr ↦ ?_) t ht
  have hrH : r ≤ (horizon : ℝ) := hr.2.le.trans
    (by norm_num [delay,questionLength,epsilon,horizon])
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  let L := fun u ↦ actualGain (ℛ) u*cueLoss s hs G hG use sourceQuery high ω i u
  let F := fun u ↦ actualGain (ℛ) u*cueForcing s hs G hG use sourceQuery high ω i u
  have hh := noisy_dissipation_bound hr.1 (b:=innovationAllowance)
    (F:=20*epsilon+200*innovationAllowance) (fun u ↦ (ℛ).W u i cue) D
    (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,cue))) L F
    (((continuous_apply _).comp (ℛ).state.continuous).continuousOn)
    (physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl hr.1)
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hrH)) _)
    (fun u hu ↦ physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl hu.1 hu.2)
    (by positivity [epsilon_pos,allowance_pos]) (by
      intro u hu
      have huH : u ∈ Icc (0 : ℝ) horizon := ⟨hu.1,hu.2.trans hrH⟩
      have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
      have hQ := abs_le.mp (zero_row_remainder s hs G hG use sourceQuery high ω hb u huH i
        (fun k ↦ initial_question_row i k hi))
      have hx := delay_background_bound s hs G hG use sourceQuery high ω hω hb u
        ⟨hu.1,hu.2.trans hr.2.le⟩ i hib
      rw [hi0,zero_mul,zero_add] at hx
      have hx0 : 0 ≤ (ℛ).x u i := ((ℛ).realPath u).property.1 i
      have he : (ℛ).data.drive ((ℛ).input u i) ((ℛ).pulse u i)
          (mindValue ((ℛ).state u) i)=0 := by
        rw [actual_delay_input s hs G hG use sourceQuery high ω hω u
          ⟨hu.1,hu.2.trans_lt hr.2⟩,
          delay_native_focus s hs G hG use sourceQuery high ω hω hb u
            ⟨hu.1,hu.2.trans hr.2.le⟩ i]
        change drive (delayInput use high u i) (if i=event then 1 else 0) _=0
        have hip : i ≠ primary := by
          rcases hi with rfl | rfl <;> norm_num [cue,source,primary]
        simp [delayInput,ordinaryInput_background use u i hib,hib.1,hip,drive]
      have hf : |cueForcing s hs G hG use sourceQuery high ω i u| ≤
          10*epsilon+54*innovationAllowance := by
        unfold cueForcing
        rw [he]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      dsimp only [F]
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ actualGain (ℛ) u)]
      have hmul := mul_le_mul hm.2.le hf (abs_nonneg _) (by norm_num : (0 : ℝ)≤2)
      linarith [allowance_pos])
    (by
      intro u hu
      exact mul_nonneg (by linarith [(actual_gain_bounds s hs G hG use sourceQuery high ω u).1])
        (cueLoss_nonnegative s hs G hG use sourceQuery high ω i u))
    (by
      intro u hu
      dsimp only [D,L,F]
      rw [cue_parts s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans hrH⟩ i]
      ring)
  rw [relation_initial,initial_question_row i cue hi,abs_zero] at hh
  have hr100 : r ≤ (100 : ℝ) := hr.2.le.trans
    (by norm_num [delay,questionLength,epsilon])
  have hεr := mul_le_mul_of_nonneg_left hr100 epsilon_pos.le
  have hbr := mul_le_mul_of_nonneg_left hr100 allowance_pos.le
  have hnum : 2000*epsilon+20002*innovationAllowance ≤ errorBudget/10000 := by
    norm_num [epsilon,innovationAllowance,errorBudget]
  nlinarith

end
end MindFormal.RetellingSeparation.Symmetric
