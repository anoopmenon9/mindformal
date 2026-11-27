import MindFormal.Example.RetellingSeparation.SwitchedBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG Use.switched sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "F" => cueForcing s hs G hG Use.switched sourceQuery high ω
local notation "L" => cueLoss s hs G hG Use.switched sourceQuery high ω

theorem switched_replacement_activity
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Ico (2 : ℝ) delay) :
    149/1000 < (ℛ).x t replacement := by
  have hx := delay_used_reference s hs G hG Use.switched sourceQuery high ω hω hb
    (a:=1) (by norm_num) (by linarith [ht.1]) ht.2 replacement (Or.inr rfl) (by
      intro u hu
      simp [ordinaryInput,not_lt.mpr hu.1.le])
  have hx1 : 0 ≤ (ℛ).x 1 replacement := ((ℛ).realPath 1).property.1 replacement
  have hExp : Real.exp (-(ℛ).data.activity.ν*(t-1)) ≤ (1/1024:ℝ) := by
    have h := exp_neg_ten (a:=(ℛ).data.activity.ν*(t-1)) (by
      change 10 ≤ ((10^20:ℚ):ℝ)*(t-1)
      norm_num
      linarith [ht.1])
    norm_num at h
    simpa only [← neg_mul] using h
  have hE0 := Real.exp_pos (-(ℛ).data.activity.ν*(t-1))
  have hbnum : 4*innovationAllowance < (1/10000:ℝ) := by norm_num [innovationAllowance,epsilon]
  dsimp only [referenceActivity] at hx
  nlinarith

theorem switched_replacement_parts
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Ico (2 : ℝ) delay) :
    2499/1000 ≤ F replacement t ∧ F replacement t ≤ 1293/500 ∧
      7/100 ≤ L replacement t ∧ L replacement t ≤ 43/500 := by
  have ht0 : 0 ≤ t := (by norm_num : (0:ℝ)≤2).trans ht.1
  have he := delay_detail_envelope s hs G hG Use.switched sourceQuery high ω hω hb
    ⟨ht0,ht.2⟩ replacement (Or.inr rfl)
  have hx := switched_replacement_activity s hs G hG sourceQuery high ω hω hb ht
  have hd := delay_detail_drive s hs G hG Use.switched sourceQuery high ω hω hb t
    ⟨ht0,ht.2⟩ replacement (Or.inr rfl) (by simp [ordinaryInput,not_lt.mpr (by linarith [ht.1] :
      1≤t)])
  have hQ := abs_le.mp (delay_rowRemainder s hs G hG Use.switched sourceQuery high ω hω hb t
    ⟨ht0,ht.2⟩ replacement (Or.inr (Or.inr rfl)))
  have hN : delayNuisance < (1/1000:ℝ) := by norm_num [delayNuisance,epsilon,innovationAllowance]
  have hx0 (i : Contents) : 0 ≤ (ℛ).x t i := ((ℛ).realPath t).property.1 i
  refine ⟨?_,he.2.1,?_,he.2.2.2⟩
  · dsimp only [cueForcing]
    linarith [hd.1,hQ.2]
  · dsimp only [cueLoss]
    nlinarith [hx0 cue,hx0 original,hx0 replacement,epsilon_pos]

theorem switched_replacement_cue_strict
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Ico (2 : ℝ) delay) :
    relaxation (43/500) 28 0 (t-2)-2*innovationAllowance ≤ (ℛ).W t replacement cue ∧
      (ℛ).W t replacement cue ≤ 75/2+2*innovationAllowance := by
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl
    (replacement,cue))
  let ξ : ℝ → ℝ := fun u ↦ (ℛ).driver u.toNNReal (.inl (replacement,cue))
  have htH : t ≤ (horizon:ℝ) := ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])
  have h2 : (2:ℝ) < delay := by linarith [delay_gt]
  have hξ : ∀ u ∈ Icc (2:ℝ) t, |ξ u| ≤ innovationAllowance := fun u hu ↦
    hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) _
  have hinc : ∀ u ∈ Icc (2:ℝ) t,(ℛ).W t replacement cue-(ℛ).W u replacement cue=
      (∫ v in u..t,D v)+(ξ t-ξ u) := fun u hu ↦
    physicalGlobal_increment ℛ (.inl (replacement,cue)) rfl (by linarith [hu.1]) hu.2
  have hc : Continuous (fun u ↦ (ℛ).W u replacement cue) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hDi : IntervalIntegrable D volume 2 t :=
    physicalGlobal_drift_coordinate_integrable ℛ _ (by norm_num) ht.1
  have heq (u : ℝ) (hu : u ∈ Icc (2:ℝ) t) :
      D u=actualGain ℛ u*(F replacement u-L replacement u*(ℛ).W u replacement cue) :=
    cue_parts s hs G hG Use.switched sourceQuery high ω hb u ⟨by linarith [hu.1],hu.2.trans htH⟩
      replacement
  have hp (u : ℝ) (hu : u ∈ Icc (2:ℝ) t) :=
    switched_replacement_parts s hs G hG sourceQuery high ω hω hb ⟨hu.1,hu.2.trans_lt ht.2⟩
  constructor
  · apply positive_gain_relaxation_lower ht.1 (fun u ↦ (ℛ).W u replacement cue) D ξ
      (actualGain ℛ) (F replacement) (L replacement) hc.continuousOn hDi hξ hinc
      (by norm_num) (by norm_num) (by norm_num) ?_ heq
      (fun u _ ↦ (actual_gain_bounds s hs G hG Use.switched sourceQuery high ω u).1)
      (fun u hu ↦ ⟨by linarith [(hp u hu).2.2.1],(hp u hu).2.2.2⟩)
      (fun u hu ↦ by linarith [(hp u hu).1])
    linarith [delay_detail_cue_positive s hs G hG Use.switched sourceQuery high ω hω hb
      ⟨by norm_num,h2⟩ replacement (Or.inr rfl)]
  · apply positive_gain_ceiling ht.1 (fun u ↦ (ℛ).W u replacement cue) D ξ
      (actualGain ℛ) (F replacement) (L replacement) hc.continuousOn hDi hξ hinc
      ?_ heq (fun u _ ↦ by linarith [(actual_gain_bounds s hs G hG Use.switched sourceQuery high ω
        u).1])
      (fun u hu ↦ by linarith [(hp u hu).2.2.1])
      (fun u hu ↦ by linarith [(hp u hu).2.1,(hp u hu).2.2.1])
    have hh := delay_detail_cue_linear_upper s hs G hG Use.switched sourceQuery high ω hω hb
      ⟨by norm_num,h2⟩ replacement (Or.inr rfl)
    rw [show initialRelation replacement cue=6 by norm_num
      [initialRelation,replacement,original,cue]] at hh
    have hbn : 2*innovationAllowance < (1:ℝ) := by norm_num [innovationAllowance,epsilon]
    linarith

theorem switched_original_cue_strict
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Ico (1 : ℝ) delay) : (ℛ).W t original cue ≤ 133/10 := by
  have htH : t ≤ (horizon:ℝ) := ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])
  have h1 : (1:ℝ) < delay := by linarith [delay_gt]
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl
    (original,cue))
  let boundFn := fun u ↦ 50000*epsilon+100000*innovationAllowance+20001*(ℛ).x u original
  have hxc : Continuous (fun u ↦ (ℛ).x u original) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hFi : IntervalIntegrable boundFn volume 1 t :=
    (continuous_const.add (hxc.const_mul 20001)).intervalIntegrable _ _
  have hh := increment_bill ht.1 (fun u ↦ (ℛ).W u original cue) D
    (fun u ↦ (ℛ).driver u.toNNReal (.inl (original,cue))) boundFn
    (physicalGlobal_drift_coordinate_integrable ℛ _ (by norm_num) ht.1) hFi
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) _)
    (physicalGlobal_increment ℛ (.inl (original,cue)) rfl (by norm_num) ht.1)
    (fun u hu ↦ delay_unused_drift s hs G hG Use.switched sourceQuery high ω hω hb u
      ⟨by linarith [hu.1],hu.2.trans_lt ht.2⟩ original (Or.inl rfl)
      (by simp [ordinaryInput,not_lt.mpr hu.1,original,replacement]))
  have hI := zero_target_integral ℛ original (a:=1) (by norm_num) ht.1 allowance_pos.le
    (fun u hu ↦ delay_unused_zero_target s hs G hG Use.switched sourceQuery high ω hω hb u
      ⟨by linarith [hu.1],hu.2.trans_lt ht.2⟩ original (Or.inl rfl)
      (by simp [ordinaryInput,not_lt.mpr hu.1.le,original,replacement]))
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) _)
  change (∫ u in (1:ℝ)..t,(ℛ).x u original) ≤ (ℛ).x 1
    original/((10^20:ℚ):ℝ)+8*innovationAllowance*(t-1) at hI
  have hx1 := (activity_cap s hs G hG Use.switched sourceQuery high ω hb 1
    ⟨by norm_num,by norm_num [horizon]⟩ original).2
  have hW1 := delay_detail_cue_linear_upper s hs G hG Use.switched sourceQuery high ω hω hb
    ⟨by norm_num,h1⟩ original (Or.inl rfl)
  rw [show initialRelation original cue=8 by norm_num [initialRelation,original,cue]] at hW1
  dsimp only [boundFn] at hh
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hxc.const_mul
    20001).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hh
  have ht100 : t < 100 := ht.2.trans (by norm_num [delay,questionLength,epsilon])
  have hi : (∫ u in (1:ℝ)..t,(ℛ).x u original) ≤ (101/100)*epsilon+800*innovationAllowance := by
    have hI' : (∫ u in (1:ℝ)..t,(ℛ).x u original) ≤
        (ℛ).x 1 original*epsilon+8*innovationAllowance*(t-1) := by
      convert hI using 1 ; norm_num [epsilon,div_eq_mul_inv]
    nlinarith [epsilon_pos,allowance_pos]
  have hn : 100*(50000*epsilon+100000*innovationAllowance)+
      20001*((101/100)*epsilon+800*innovationAllowance)+4*innovationAllowance < (1/10:ℝ) := by
    norm_num [epsilon,innovationAllowance]
  have htm := mul_le_mul_of_nonneg_right (show t-1 ≤ (100:ℝ) by linarith)
    (show 0 ≤ 50000*epsilon+100000*innovationAllowance by positivity [epsilon_pos,allowance_pos])
  linarith [abs_le.mp hh |>.2]

theorem switched_delay_weights
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    9/10 ≤ (ℛ).W delay original cue ∧ (ℛ).W delay original cue ≤ 133/10 ∧
      27 < (ℛ).W delay replacement cue ∧ (ℛ).W delay replacement cue < 38 := by
  have hD2 : (2:ℝ)<delay := by linarith [delay_gt]
  have hwc (i : Contents) : Continuous (fun u ↦ (ℛ).W u i cue) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hlow := closure_minimal (show Ico (2:ℝ) delay ⊆
      {u | relaxation (43/500) 28 0 (u-2)-(ℛ).W u replacement cue ≤ 2*innovationAllowance} from by
        intro u hu
        have hh := (switched_replacement_cue_strict s hs G hG sourceQuery high ω hω hb hu).1
        change relaxation (43/500) 28 0 (u-2)-(ℛ).W u replacement cue ≤ 2*innovationAllowance
        linarith)
    (isClosed_le (by unfold relaxation; fun_prop) continuous_const)
  rw [closure_Ico hD2.ne] at hlow
  have hl := hlow (show delay ∈ Icc (2:ℝ) delay from ⟨hD2.le,le_rfl⟩)
  have hu := closure_minimal (show Ico (2:ℝ) delay ⊆
      {u | (ℛ).W u replacement cue ≤ 75/2+2*innovationAllowance} from
        fun u hu ↦ (switched_replacement_cue_strict s hs G hG sourceQuery high ω hω hb hu).2)
    (isClosed_le (hwc replacement) continuous_const)
  rw [closure_Ico hD2.ne] at hu
  have hu' := hu (show delay ∈ Icc (2:ℝ) delay from ⟨hD2.le,le_rfl⟩)
  have hd := closure_minimal (show Ico (1:ℝ) delay ⊆ {u | (ℛ).W u original cue ≤ 133/10} from
      fun u hu ↦ switched_original_cue_strict s hs G hG sourceQuery high ω hω hb hu)
    (isClosed_le (hwc original) continuous_const)
  rw [closure_Ico (show (1:ℝ)≠delay by linarith [delay_gt])] at hd
  have hd' := hd (show delay ∈ Icc (1:ℝ) delay from ⟨by linarith [delay_gt],le_rfl⟩)
  have hp := closed_prefix_le (show Continuous (fun u : ℝ ↦ (9/10:ℝ)-(ℛ).W u original cue) from
      continuous_const.sub (hwc original))
    (show (0:ℝ)<delay by linarith [delay_gt]) (b:=0) (by
      intro u hu
      linarith [delay_detail_cue_positive s hs G hG Use.switched sourceQuery high ω hω hb hu
        original (Or.inl rfl)])
    delay ⟨by linarith [delay_gt],le_rfl⟩
  have he : Real.exp (-(43/500)*(delay-2)) ≤ (1/128:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith [delay_gt])).trans exp_neg_seven_le
  have hbnum : 2*innovationAllowance < (1/1000:ℝ) := by norm_num [innovationAllowance,epsilon]
  change relaxation (43/500) 28 0 (delay-2)-(ℛ).W delay replacement cue ≤
    2*innovationAllowance at hl
  change (ℛ).W delay replacement cue ≤ 75/2+2*innovationAllowance at hu'
  change (ℛ).W delay original cue ≤ 133/10 at hd'
  dsimp only [relaxation] at hl
  exact ⟨by linarith,hd',by linarith,by linarith⟩
end
end MindFormal.RetellingSeparation
