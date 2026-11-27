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

def unusedWriteBill : ℝ := 10^7*epsilon+10^8*innovationAllowance

theorem unusedWriteBill_small : 2*unusedWriteBill < errorBudget/1000 := by
  norm_num [unusedWriteBill,epsilon,innovationAllowance,errorBudget]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem delay_unused_drift
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement) (hu : ordinaryInput use t i = 0) :
    |assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,cue))| ≤
      50000*epsilon+100000*innovationAllowance+20001*(ℛ).x t i := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨ht.1,ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])⟩
  have hq := delay_native_focus s hs G hG use sourceQuery high ω hω hb
  have hp := delay_prediction_bill s hs G hG use sourceQuery high ω hω hb ht.1 ht.2
    (fun u hu j ↦ hq u ⟨hu.1,hu.2.trans ht.2.le⟩ j) t ⟨ht.1,le_rfl⟩ i (Or.inr hi)
  have hx := (activity_cap s hs G hG use sourceQuery high ω hb t htH i).1
  have hw := all_relations_bound s hs G hG use sourceQuery high ω hb t htH i cue
  have hpi : (ℛ).pulse t i=0 := by
    rw [hq t ⟨ht.1,ht.2.le⟩ i]
    rcases hi with rfl | rfl <;> norm_num [original,replacement,event]
  have hd : (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i)=0 := by
    rw [delay_detail_input s hs G hG use sourceQuery high ω hω ht.2 t ⟨ht.1,le_rfl⟩ i hi,hu,hpi]
    change drive 0 0 (mindValue ((ℛ).state t) i)=0
    simp [drive]
  have he : |actualError (ℛ) i t| ≤ 50000*epsilon+100000*innovationAllowance := by
    unfold actualError
    change |(ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i)-
      ∑ k,(ℛ).W t i k*(ℛ).x t k| ≤ _
    simpa only [hd,zero_sub,abs_neg] using hp
  have hw' : |1-(ℛ).W t i cue| ≤ 20001 := (abs_sub _ _).trans (by norm_num; linarith)
  have hbind : |(1/2)*(ℛ).x t i*(1-(ℛ).W t i cue)| ≤ (1/2)*(ℛ).x t i*20001 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ)≤1/2),abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left hw' (mul_nonneg (by norm_num) hx)
  have hpred : |(1/2)*actualError (ℛ) i t| ≤
      (1/2)*(50000*epsilon+100000*innovationAllowance) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ)≤1/2)]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  rw [full_writer s hs G hG use sourceQuery high ω hb t htH]
  have hpc : preparedPresence cue=1 := by simp [preparedPresence]
  rw [hpc,mul_one,abs_mul]
  have hm := actual_gain_bounds s hs G hG use sourceQuery high ω t
  rw [abs_of_nonneg (by linarith : 0 ≤ actualGain (ℛ) t)]
  have hsum := (abs_add_le _ _).trans (add_le_add hpred hbind)
  have hmul := mul_le_mul hm.2.le hsum (abs_nonneg _) (by norm_num : (0 : ℝ)≤2)
  nlinarith

theorem delay_unused_cue
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement)
    (hu : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u i = 0) :
    |(ℛ).W t i cue-initialRelation i cue| ≤ unusedWriteBill := by
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  have hc : Continuous (fun u ↦ |(ℛ).W u i cue-initialRelation i cue|) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  apply closed_prefix_le hc hD0 (fun r hr ↦ ?_) t ht
  have hrH : r ≤ (horizon : ℝ) := hr.2.le.trans
    (by norm_num [delay,questionLength,epsilon,horizon])
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  let F := fun u ↦ 50000*epsilon+100000*innovationAllowance+20001*(ℛ).x u i
  have hxc : Continuous (fun u ↦ (ℛ).x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hFi : IntervalIntegrable F volume 0 r :=
    (continuous_const.add (hxc.const_mul 20001)).intervalIntegrable _ _
  have hh := increment_bill hr.1 (fun u ↦ (ℛ).W u i cue) D
    (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,cue))) F
    (physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl hr.1) hFi
    (fun u hu' ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu'.2.trans hrH)) _)
    (physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl le_rfl hr.1)
    (fun u hu' ↦ delay_unused_drift s hs G hG use sourceQuery high ω hω hb u
      ⟨hu'.1,hu'.2.trans_lt hr.2⟩ i hi (hu u ⟨hu'.1,hu'.2.trans_lt hr.2⟩))
  rw [relation_initial] at hh
  dsimp only [F] at hh
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((hxc.const_mul 20001).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
  have hI := delay_unused_integral s hs G hG use sourceQuery high ω hω hb r ⟨hr.1,hr.2.le⟩ i hi hu
  have hr100 : r < (100 : ℝ) := hr.2.trans
    (by norm_num [delay,questionLength,epsilon])
  have heps := epsilon_pos
  have hb0 := allowance_pos
  have hεr := mul_le_mul_of_nonneg_left hr100.le heps.le
  have hbr := mul_le_mul_of_nonneg_left hr100.le hb0.le
  unfold unusedWriteBill
  nlinarith

end
end MindFormal.RetellingSeparation.Symmetric
