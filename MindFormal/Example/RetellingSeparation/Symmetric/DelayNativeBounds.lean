import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayFocus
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

theorem delay_used_reference
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t < delay)
    (i : Contents) (hi : i = original ∨ i = replacement)
    (hu : ∀ u ∈ Ioc a t, ordinaryInput use u i = 5) :
    referenceActivity (ℛ).data.activity.ν (3/20) ((ℛ).x a i) (t-a)-
      4*innovationAllowance ≤ (ℛ).x t i := by
  have ht0 := ha.trans hat
  have htH : t ≤ (horizon : ℝ) := ht.le.trans
    (by norm_num [delay,questionLength,epsilon,horizon])
  have hh := (ℛ).activity_from_bounds i ha hat (lo:=3/20) (hi:=1) (b:=2*innovationAllowance)
    (by norm_num) (by norm_num) (by norm_num) (by positivity [allowance_pos])
    (fun u h ↦ ⟨(delay_used_target_bounds s hs G hG use sourceQuery high ω hω hb ht0 ht
      (fun v hv j ↦ delay_native_focus s hs G hG use sourceQuery high ω hω hb v
        ⟨hv.1,hv.2.trans ht.le⟩ j) u ⟨ha.trans h.1.le,h.2⟩ i hi (hu u h)).1,
      by linarith [((ℛ).target_bounds i u).2,(ℛ).data.activity.g_pos]⟩) (by
        intro u h
        have h1 := hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (h.2.trans htH))
          (.inr (.inl i))
        have h0 := hb a.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hat.trans htH))
          (.inr (.inl i))
        exact (abs_sub _ _).trans (by linarith))
  change referenceActivity (ℛ).data.activity.ν (3/20) ((ℛ).x a i) (t-a)-
    2*(2*innovationAllowance) ≤ (ℛ).x t i ∧ _ at hh
  linarith [hh.1]

theorem delay_activity_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) :
    3/4-4*innovationAllowance ≤ (ℛ).x t event ∧
      ∀ i, i ≠ event → (ℛ).x t i ≤ 1/5+8*innovationAllowance := by
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  constructor
  · have hc : Continuous (fun u ↦ -(ℛ).x u event) := by
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    have hh := closed_prefix_le hc hD0 (b:=-(3/4-4*innovationAllowance)) (by
      intro u hu
      have hx := delay_event_activity s hs G hG use sourceQuery high ω hω hb hu.1 hu.2
        (fun v hv j ↦ delay_native_focus s hs G hG use sourceQuery high ω hω hb v
          ⟨hv.1,hv.2.trans hu.2.le⟩ j) u ⟨hu.1,le_rfl⟩
      linarith)
    have hh' := hh t ht
    linarith
  · intro i hi
    have hc : Continuous (fun u ↦ (ℛ).x u i) := by
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    apply closed_prefix_le hc hD0 (fun u hu ↦
      delay_other_activity s hs G hG use sourceQuery high ω hω hb hu.1 hu.2
        (fun v hv j ↦ delay_native_focus s hs G hG use sourceQuery high ω hω hb v
          ⟨hv.1,hv.2.trans hu.2.le⟩ j) u ⟨hu.1,le_rfl⟩ i hi) t ht

theorem delay_background_bound
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents) (hi : background i) :
    (ℛ).x t i ≤ initialActivity i*Real.exp (-(ℛ).data.activity.ν*t)+8*innovationAllowance := by
  have hc : Continuous (fun u ↦ (ℛ).x u i-
      initialActivity i*Real.exp (-(ℛ).data.activity.ν*u)) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  have hh := closed_prefix_le hc hD0 (b:=8*innovationAllowance) (by
    intro u hu
    have hx := delay_background_activity s hs G hG use sourceQuery high ω hω hb hu.1 hu.2
      (fun v hv j ↦ delay_native_focus s hs G hG use sourceQuery high ω hω hb v
        ⟨hv.1,hv.2.trans hu.2.le⟩ j) u ⟨hu.1,le_rfl⟩ i hi
    linarith)
  have hh' := hh t ht
  linarith

theorem delay_used_activity
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement)) :
    3/20-4*innovationAllowance ≤ (ℛ).x t i ∧ (ℛ).x t i ≤ 4/25+4*innovationAllowance := by
  have hid : i=original ∨ i=replacement := hi.imp And.right And.right
  have hinput (u : ℝ) : ordinaryInput use u i=5 := by
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ordinaryInput]
  have hi0 : initialActivity i=3/20 := by
    rcases hid with rfl | rfl <;> norm_num [initialActivity,event,original,replacement]
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  constructor
  · have hc : Continuous (fun u ↦ -(ℛ).x u i) := by
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    have hh := closed_prefix_le hc hD0 (b:=-(3/20-4*innovationAllowance)) (by
      intro u hu
      have hx := delay_used_reference s hs G hG use sourceQuery high ω hω hb
        (a:=0) le_rfl hu.1 hu.2 i hid (fun _ _ ↦ hinput _)
      unfold PhysicalGlobalData.x at hx
      rw [experiment_initial] at hx
      change referenceActivity (ℛ).data.activity.ν (3/20) (initialActivity i) (u-0)-
        4*innovationAllowance ≤ (ℛ).x u i at hx
      rw [hi0] at hx
      simp only [referenceActivity,sub_self,zero_mul,add_zero] at hx
      linarith)
    have hh' := hh t ht
    linarith
  · have hc : Continuous (fun u ↦ (ℛ).x u i) := by
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    apply closed_prefix_le hc hD0 (fun u hu ↦
      delay_detail_activity_upper s hs G hG use sourceQuery high ω hω hb hu.1 hu.2
        (fun v hv j ↦ delay_native_focus s hs G hG use sourceQuery high ω hω hb v
          ⟨hv.1,hv.2.trans hu.2.le⟩ j) u ⟨hu.1,le_rfl⟩ i hid) t ht

theorem delay_unused_zero_target
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement) (hu : ordinaryInput use t i = 0) :
    (ℛ).target i t=0 := by
  rw [target_read,normalizedTarget,
    delay_unused_J s hs G hG use sourceQuery high ω hω hb ht.1 ht.2
      (fun v hv j ↦ delay_native_focus s hs G hG use sourceQuery high ω hω hb v
        ⟨hv.1,hv.2.trans ht.2.le⟩ j) t ⟨ht.1,le_rfl⟩ i hi hu]
  norm_num

theorem delay_unused_activity
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement)
    (hu : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u i = 0) :
    (ℛ).x t i ≤ (3/20)*Real.exp (-(ℛ).data.activity.ν*t)+8*innovationAllowance := by
  have hc : Continuous (fun u ↦ (ℛ).x u i-
      (3/20)*Real.exp (-(ℛ).data.activity.ν*u)) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  have hh := closed_prefix_le hc hD0 (b:=8*innovationAllowance) (by
    intro u hu'
    have hx := zero_target_restart (ℛ) i (a:=0) le_rfl hu'.1 allowance_pos.le
      (fun v hv ↦ delay_unused_zero_target s hs G hG use sourceQuery high ω hω hb v
        ⟨hv.1.le,hv.2.trans_lt hu'.2⟩ i hi (hu v ⟨hv.1.le,hv.2.trans_lt hu'.2⟩))
      (fun v hv ↦ hb v.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
        (hv.2.trans hu'.2.le |>.trans (by norm_num [delay,questionLength,epsilon,horizon]))) _)
    rw [experiment_initial] at hx
    have hi0 : initialActivity i=3/20 := by
      rcases hi with rfl | rfl <;> norm_num [initialActivity,event,original,replacement]
    change (ℛ).x u i ≤ initialActivity i*Real.exp (-(ℛ).data.activity.ν*(u-0))+
      8*innovationAllowance at hx
    rw [hi0,sub_zero] at hx
    linarith)
  have hh' := hh t ht
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
