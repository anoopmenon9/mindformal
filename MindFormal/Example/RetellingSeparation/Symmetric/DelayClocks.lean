import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayNativeBounds
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem exp_small_source : 7*Real.exp (-7)+4*innovationAllowance < (1/100 : ℝ) := by
  have h1 : (8/3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h7 : (8/3 : ℝ)^7 ≤ Real.exp 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤8/3) h1.le 7
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat,mul_one] using h
  rw [Real.exp_neg]
  have hr := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<(8/3)^7) h7)
  norm_num [innovationAllowance,epsilon] at *
  linarith

theorem exp_positive_source : 0 < 7*Real.exp (-101)-4*innovationAllowance := by
  have h1 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h101 : Real.exp 101 ≤ (3 : ℝ)^101 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le h1 101
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] using h
  rw [Real.exp_neg]
  have hr := one_div_le_one_div_of_le (Real.exp_pos 101) h101
  norm_num [innovationAllowance,epsilon] at *
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "A" => receiverClock s hs G hG use sourceQuery high ω

theorem delay_unused_integral
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement)
    (hu : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u i = 0) :
    (∫ u in (0 : ℝ)..t,(ℛ).x u i) ≤ (3/20)*epsilon+8*innovationAllowance*t := by
  have hxc : Continuous (fun u ↦ (ℛ).x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hc : Continuous (fun u ↦ (∫ v in (0 : ℝ)..u,(ℛ).x v i)-8*innovationAllowance*u) :=
    continuous_iff_continuousAt.mpr fun u ↦
      ((hxc.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt.sub (by fun_prop))
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  have hh := closed_prefix_le hc hD0 (b:=(3/20)*epsilon) (by
    intro u hu'
    have hx := zero_target_integral (ℛ) i (a:=0) le_rfl hu'.1 allowance_pos.le
      (fun v hv ↦ delay_unused_zero_target s hs G hG use sourceQuery high ω hω hb v
        ⟨hv.1.le,hv.2.trans_lt hu'.2⟩ i hi (hu v ⟨hv.1.le,hv.2.trans_lt hu'.2⟩))
      (fun v hv ↦ hb v.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
        (hv.2.trans hu'.2.le |>.trans (by norm_num [delay,questionLength,epsilon,horizon]))) _)
    rw [experiment_initial] at hx
    have hi0 : initialActivity i=3/20 := by
      rcases hi with rfl | rfl <;> norm_num [initialActivity,event,original,replacement]
    change (∫ v in (0 : ℝ)..u,(ℛ).x v i) ≤ initialActivity i/((10^20 : ℚ) : ℝ)+
      8*innovationAllowance*(u-0) at hx
    rw [hi0] at hx
    norm_num [epsilon] at hx ⊢
    linarith)
  have hh' := hh t ht
  linarith

theorem delay_clock_upper
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents) : A i t < 101 := by
  have hD100 : delay < (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
  have hh : A i t ≤ (101/100)*t := by
    unfold receiverClock
    calc
      _ ≤ ∫ _u in (0 : ℝ)..t,(101/100 : ℝ) := by
        apply intervalIntegral.integral_mono_on ht.1 (ProjectedHistory.loss_integrable (ℛ) i ht.1)
          intervalIntegrable_const
        intro u hu
        rw [receiver_loss]
        have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
        have hx := activity_cap s hs G hG use sourceQuery high ω hb u
          ⟨hu.1,hu.2.trans (ht.2.trans (by norm_num [delay,questionLength,epsilon,horizon]))⟩ i
        nlinarith
      _ = _ := by simp; ring
  have ht100 := ht.2.trans_lt hD100
  linarith

theorem delay_used_clock
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (i : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement)) :
    7 < A i delay ∧ A i delay < 101 := by
  have hD0 : 0 ≤ delay := (by norm_num : (0 : ℝ)≤99).trans delay_gt.le
  constructor
  · have hh : (37/500)*delay ≤ A i delay := by
      unfold receiverClock
      calc
        _ = ∫ _u in (0 : ℝ)..delay,(37/500 : ℝ) := by simp; ring
        _ ≤ _ := by
          apply intervalIntegral.integral_mono_on hD0 intervalIntegrable_const
            (ProjectedHistory.loss_integrable (ℛ) i hD0)
          intro u hu
          rw [receiver_loss]
          have hx := delay_used_activity s hs G hG use sourceQuery high ω hω hb u hu i hi
          have hx0 := ((ℛ).realPath u).property.1 i
          have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
          have hbnum : innovationAllowance < (1/10000 : ℝ) := by norm_num
            [innovationAllowance,epsilon]
          nlinarith
    linarith [delay_gt]
  · exact delay_clock_upper s hs G hG use sourceQuery high ω hb delay ⟨hD0,le_rfl⟩ i

theorem delay_unused_clock
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement)
    (hu : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u i = 0) :
    A i t ≤ (3/20)*epsilon+8*innovationAllowance*t := by
  have hxc : Continuous (fun u ↦ (ℛ).x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hh : A i t ≤ ∫ u in (0 : ℝ)..t,(ℛ).x u i := by
    unfold receiverClock
    apply intervalIntegral.integral_mono_on ht.1 (ProjectedHistory.loss_integrable (ℛ) i ht.1)
      (hxc.intervalIntegrable _ _)
    intro u _
    rw [receiver_loss]
    have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
    have hx0 := ((ℛ).realPath u).property.1 i
    change 0 ≤ (ℛ).x u i at hx0
    nlinarith
  exact hh.trans (delay_unused_integral s hs G hG use sourceQuery high ω hω hb t ht i hi hu)

theorem delay_source_contracted
    (hω : (experiment s hs G hG .original sourceQuery high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG .original sourceQuery high preparation).supportHistory ω).driver t
        c| ≤
        innovationAllowance) :
    let R := (experiment s hs G hG .original sourceQuery high preparation).supportHistory ω
    0 < R.W delay original source-R.W delay original otherSource ∧
      R.W delay original source-R.W delay original otherSource < 1/100 := by
  dsimp only
  have hD0 : 0 ≤ delay := (by norm_num : (0 : ℝ)≤99).trans delay_gt.le
  have htH : delay ∈ Icc (0 : ℝ) horizon :=
    ⟨hD0,by norm_num [delay,questionLength,epsilon,horizon]⟩
  have hA := delay_used_clock s hs G hG .original sourceQuery high ω hω hb original (Or.inl
    ⟨rfl,rfl⟩)
  have hh := abs_le.mp (source_contrast_retention s hs G hG .original sourceQuery high ω hb delay
    htH)
  have hlo := Real.exp_le_exp.mpr (neg_le_neg hA.2.le)
  have hhi := Real.exp_le_exp.mpr (neg_le_neg hA.1.le)
  constructor <;> linarith [exp_positive_source,exp_small_source]

end
end MindFormal.RetellingSeparation.Symmetric
