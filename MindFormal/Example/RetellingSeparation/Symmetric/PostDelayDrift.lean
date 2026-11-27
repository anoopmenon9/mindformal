import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

/-- Both full signed writers are included. After external detail support
stops, their absolute cue write is bounded by actual receiver/cue/source
activity and the original full-row remainder. -/
theorem detail_drift_after_delay
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay horizon)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement) (hw : |(ℛ).W t i cue| ≤ 40) :
    |assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,cue))| ≤
      41*(ℛ).x t i+40*(ℛ).x t cue+8*(ℛ).x t source+200*epsilon+100*innovationAllowance := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t htH
  let L := (ℛ).x t i+(ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement)
  let Q := rowRemainder s hs G hG use sourceQuery high ω t i
  have hL0 : 0 ≤ L := add_nonneg (add_nonneg (hx i).1 (hx cue).1)
    (mul_nonneg epsilon_pos.le (add_nonneg (hx original).1 (hx replacement).1))
  have hQ : |Q| ≤ 8*(ℛ).x t source+20*epsilon+100*innovationAllowance :=
    core_remainder_bound s hs G hG use sourceQuery high ω hb t htH i (Or.inr hi)
  have hp : |(1/2)*L*(ℛ).W t i cue| ≤ (1/2)*L*40 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hL0)]
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) hL0)
  have hxi : |(1/2)*(ℛ).x t i| = (1/2)*(ℛ).x t i :=
    abs_of_nonneg (mul_nonneg (by norm_num) (hx i).1)
  have hqabs : |(1/2)*Q| = (1/2)*|Q| := by rw [abs_mul]; norm_num
  have hinner : |(1/2)*(ℛ).x t i-(1/2)*Q-(1/2)*L*(ℛ).W t i cue| ≤
      (1/2)*(ℛ).x t i+(1/2)*|Q|+(1/2)*L*40 := by
    calc
      _ ≤ |(1/2)*(ℛ).x t i-(1/2)*Q|+|(1/2)*L*(ℛ).W t i cue| := abs_sub _ _
      _ ≤ (|(1/2)*(ℛ).x t i|+|(1/2)*Q|)+(1/2)*L*40 :=
        add_le_add (abs_sub _ _) hp
      _ = _ := by rw [hxi,hqabs]
  have hm := actual_gain_bounds s hs G hG use sourceQuery high ω t
  have hM0 : 0 ≤ actualGain (ℛ) t := le_trans (by norm_num) hm.1
  have hmul := mul_le_mul hm.2.le hinner (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [cue_writer s hs G hG use sourceQuery high ω hb t htH i,
    detail_drive_after_delay s hs G hG use sourceQuery high ω hω t ht.1 hq i hi]
  simp only [mul_zero,zero_add]
  change |actualGain (ℛ) t*((1/2)*(ℛ).x t i-(1/2)*Q-(1/2)*L*(ℛ).W t i cue)| ≤ _
  rw [abs_mul,abs_of_nonneg hM0]
  have he := mul_le_mul_of_nonneg_left
    (show (ℛ).x t original+(ℛ).x t replacement ≤ 202/100 by linarith [(hx original).2,(hx
      replacement).2])
    epsilon_pos.le
  have hn : (20 : ℝ)*epsilon+40*epsilon*(202/100) ≤ 200*epsilon := by norm_num [epsilon]
  dsimp only [L] at hmul
  nlinarith

end
end MindFormal.RetellingSeparation.Symmetric
