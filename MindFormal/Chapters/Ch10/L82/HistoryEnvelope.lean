import MindFormal.Chapters.Ch10.L82.HistoryReference

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Deterministic LM1.6 estimates on the constructed own history.
The entering and complete-target discrepancies are the source's explicit
enclosure assumptions. No final activity error or reference control is assumed. -/
namespace MindFormal.Logic.L82
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

theorem prefix_weighted_abs_bound {H nu : ℝ} (hH : 0 ≤ H)
    (f d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 H)
    (hn : ∀ s ∈ Icc (0:ℝ) H, 0 ≤ d s)
    (hb : ∀ s ∈ Icc (0:ℝ) H, |f s| ≤ d s)
    (t s : HorizonTime H) (hst : s ≤ t) :
    |∫ r in (0:ℝ)..(s:ℝ),Real.exp (nu*r)*f r| ≤
      ∫ r in (0:ℝ)..(t:ℝ),Real.exp (nu*r)*d r := by
  have hdi : IntervalIntegrable (fun r ↦ Real.exp (nu*r)*d r) volume 0 H :=
    hd.continuousOn_mul (by fun_prop)
  have hds := hdi.mono_set (by
    rw [uIcc_of_le s.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl s.property.2)
  have hdt := hdi.mono_set (by
    rw [uIcc_of_le t.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  have he : |∫ r in (0:ℝ)..(s:ℝ),Real.exp (nu*r)*f r| ≤
      ∫ r in (0:ℝ)..(s:ℝ),Real.exp (nu*r)*d r := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le s.property.1 _ hds
    filter_upwards [] with r hr
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (hb r ⟨hr.1.le,hr.2.trans s.property.2⟩) (Real.exp_pos _).le
  apply he.trans
  apply intervalIntegral.integral_mono_interval le_rfl s.property.1 hst _ hdt
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact mul_nonneg (Real.exp_pos _).le (hn r ⟨hr.1.le,hr.2.trans t.property.2⟩)

theorem weighted_integral_nonnegative {H nu : ℝ} (d : ℝ → ℝ)
    (hn : ∀ s ∈ Icc (0:ℝ) H, 0 ≤ d s) (t : HorizonTime H) :
    0 ≤ ∫ r in (0:ℝ)..(t:ℝ),Real.exp (nu*r)*d r := by
  apply intervalIntegral.integral_nonneg t.property.1
  intro s hs
  exact mul_nonneg (Real.exp_pos _).le (hn s ⟨hs.1,hs.2.trans t.property.2⟩)

/-- This rewriting keeps the full convolution of the mismatch. A constant
terminal mismatch cannot replace the discrepancy on the preceding interval. -/
theorem mismatch_convolution {H : ℝ} (nu : ℝ)
    (d : ℝ → ℝ) (t : HorizonTime H) :
    Real.exp (-nu*t)*(∫ s in (0:ℝ)..(t:ℝ),Real.exp (nu*s)*d s) =
      ∫ s in (0:ℝ)..(t:ℝ),Real.exp (-nu*((t:ℝ)-s))*d s := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change Real.exp (-nu*t)*(Real.exp (nu*s)*d s) =
    Real.exp (-nu*((t:ℝ)-s))*d s
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The actual full target, including input returns, remains integrable
even when the received input and focus jump at native events. -/
theorem ownCompleteTarget_integrable (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (ω : Ω) :
    IntervalIntegrable (ownCompleteTarget E i ω) volume 0 (E.horizon:ℝ) :=
  native_target_integrable ((ownGlobal E ω).toFinite E.horizon) _ i

/-- A prefix bound for the actual transformed driver, derived from its
native identity. All three errors are retained before reflection. -/
theorem own_history_prefix_error (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 (E.horizon:ℝ))
    (referenceStart : ℝ) (d : ℝ → ℝ)
    (hd : IntervalIntegrable d volume 0 (E.horizon:ℝ))
    (hn : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ), 0 ≤ d s)
    (t : HorizonTime (E.horizon:ℝ)) {ω : Ω} {d0 b : ℝ}
    (hZ : ∀ s : HorizonTime (E.horizon:ℝ),
      ownHistoryZ E i ω s = mindActivity (E.start.state ω).val i+
        E.mind.activity.ν*(∫ r in (0:ℝ)..(s:ℝ),
          Real.exp (E.mind.activity.ν*r)*ownCompleteTarget E i ω r)+
        ownWeightedActivity E i (s:ℝ).toNNReal ω)
    (hstart : |mindActivity (E.start.state ω).val i-referenceStart| ≤ d0)
    (htarget : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),
      |ownCompleteTarget E i ω s-referenceTarget s| ≤ d s)
    (hnoise : ∀ s : HorizonTime (E.horizon:ℝ), s ≤ t →
      |ownWeightedActivity E i (s:ℝ).toNNReal ω| ≤ b) :
    ∀ s, s ≤ t →
      |ownHistoryZ E i ω s-
        referenceZ E.horizon.coe_nonneg E.mind.activity.ν referenceStart
          referenceTarget hreference s| ≤ d0+
        E.mind.activity.ν*(∫ r in (0:ℝ)..(t:ℝ),
          Real.exp (E.mind.activity.ν*r)*d r)+b := by
  intro s hst
  have hactual := (ownCompleteTarget_integrable E i ω).continuousOn_mul
    (show ContinuousOn (fun r : ℝ ↦ Real.exp (E.mind.activity.ν*r))
      (uIcc (0:ℝ) (E.horizon:ℝ)) by fun_prop)
  have href := hreference.continuousOn_mul
    (show ContinuousOn (fun r : ℝ ↦ Real.exp (E.mind.activity.ν*r))
      (uIcc (0:ℝ) (E.horizon:ℝ)) by fun_prop)
  have hsubset : uIcc (0:ℝ) (s:ℝ) ⊆ uIcc (0:ℝ) (E.horizon:ℝ) := by
    rw [uIcc_of_le s.property.1,uIcc_of_le E.horizon.coe_nonneg]
    exact Icc_subset_Icc le_rfl s.property.2
  have hdiff : (∫ r in (0:ℝ)..(s:ℝ),
      Real.exp (E.mind.activity.ν*r)*ownCompleteTarget E i ω r)-
      (∫ r in (0:ℝ)..(s:ℝ),Real.exp (E.mind.activity.ν*r)*referenceTarget r) =
      ∫ r in (0:ℝ)..(s:ℝ),
        Real.exp (E.mind.activity.ν*r)*(ownCompleteTarget E i ω r-referenceTarget r) := by
    rw [← intervalIntegral.integral_sub (hactual.mono_set hsubset) (href.mono_set hsubset)]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  have hi := prefix_weighted_abs_bound (nu := E.mind.activity.ν) E.horizon.coe_nonneg
    (fun r ↦ ownCompleteTarget E i ω r-referenceTarget r) d hd hn htarget t s hst
  rw [hZ]
  change |(_+_+_)-(referenceStart+E.mind.activity.ν*(∫ r in (0:ℝ)..(s:ℝ),
    Real.exp (E.mind.activity.ν*r)*referenceTarget r))| ≤ _
  have halg : (mindActivity (E.start.state ω).val i+
      E.mind.activity.ν*(∫ r in (0:ℝ)..(s:ℝ),
        Real.exp (E.mind.activity.ν*r)*ownCompleteTarget E i ω r)+
      ownWeightedActivity E i (s:ℝ).toNNReal ω)-
      (referenceStart+E.mind.activity.ν*(∫ r in (0:ℝ)..(s:ℝ),
        Real.exp (E.mind.activity.ν*r)*referenceTarget r)) =
      (mindActivity (E.start.state ω).val i-referenceStart)+
        E.mind.activity.ν*(∫ r in (0:ℝ)..(s:ℝ),
          Real.exp (E.mind.activity.ν*r)*(ownCompleteTarget E i ω r-referenceTarget r))+
        ownWeightedActivity E i (s:ℝ).toNNReal ω := by
    rw [← hdiff]
    ring
  rw [halg]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (hnoise s hst)
  apply (abs_add_le _ _).trans
  apply add_le_add hstart
  rw [abs_mul,abs_of_pos E.mind.activity.ν_pos]
  exact mul_le_mul_of_nonneg_left hi E.mind.activity.ν_pos.le

/-- Deterministic application of the actual history identity. -/
theorem own_reference_error_of_identity (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 (E.horizon:ℝ))
    (referenceStart : ℝ) (hstartRef : 0 ≤ referenceStart)
    (htargetRef : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ), 0 ≤ referenceTarget s)
    (d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 (E.horizon:ℝ))
    (hn : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ), 0 ≤ d s)
    (t : HorizonTime (E.horizon:ℝ)) {d0 b : ℝ} (hd0 : 0 ≤ d0) (hb : 0 ≤ b)
    (ω : Ω)
    (hZ : ∀ s : HorizonTime (E.horizon:ℝ),
      ownHistoryZ E i ω s = mindActivity (E.start.state ω).val i+
        E.mind.activity.ν*(∫ r in (0:ℝ)..(s:ℝ),
          Real.exp (E.mind.activity.ν*r)*ownCompleteTarget E i ω r)+
        ownWeightedActivity E i (s:ℝ).toNNReal ω)
    (hs : |mindActivity (E.start.state ω).val i-referenceStart| ≤ d0)
    (ht : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),
      |ownCompleteTarget E i ω s-referenceTarget s| ≤ d s)
    (hw : ∀ s : HorizonTime (E.horizon:ℝ), s ≤ t →
      |ownWeightedActivity E i (s:ℝ).toNNReal ω| ≤ b) :
      |mindActivity ((ownGlobal E ω).state t) i-
        referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
          referenceTarget hreference t| ≤
        2*Real.exp (-E.mind.activity.ν*t)*(d0+
          E.mind.activity.ν*(∫ r in (0:ℝ)..(t:ℝ),
            Real.exp (E.mind.activity.ν*r)*d r)+b) := by
  have hbound := own_history_prefix_error E i referenceTarget hreference referenceStart
    d hd hn t hZ hs ht hw
  rw [own_history_activity]
  change |Real.exp (-E.mind.activity.ν*t)*floorReflection (ownHistoryZ E i ω) t - _| ≤ _
  apply reflected_reference_error E.horizon.coe_nonneg E.mind.activity.ν_pos.le
    hstartRef referenceTarget hreference htargetRef (ownHistoryZ E i ω) t _ hbound
  exact add_nonneg (add_nonneg hd0 (mul_nonneg E.mind.activity.ν_pos.le
    (weighted_integral_nonnegative d hn t))) hb

/-- Native LM1.6 pathwise error. The source enclosure is on the entire
target/input history, and the innovation is the actual adapted row on the
same probability space. No activity-error conclusion is a supplied premise. -/
theorem own_reference_error (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 (E.horizon:ℝ))
    (referenceStart : ℝ) (hstartRef : 0 ≤ referenceStart)
    (htargetRef : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ), 0 ≤ referenceTarget s)
    (d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 (E.horizon:ℝ))
    (hn : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ), 0 ≤ d s)
    (t : HorizonTime (E.horizon:ℝ)) {d0 b : ℝ} (hd0 : 0 ≤ d0) (hb : 0 ≤ b) :
    ∀ᵐ ω ∂E.ground.μ,
      |mindActivity (E.start.state ω).val i-referenceStart| ≤ d0 →
      (∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),
        |ownCompleteTarget E i ω s-referenceTarget s| ≤ d s) →
      (∀ s : HorizonTime (E.horizon:ℝ), s ≤ t →
        |ownWeightedActivity E i (s:ℝ).toNNReal ω| ≤ b) →
      |mindActivity ((ownGlobal E ω).state t) i-
        referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
          referenceTarget hreference t| ≤
        2*Real.exp (-E.mind.activity.ν*t)*(d0+
          E.mind.activity.ν*(∫ r in (0:ℝ)..(t:ℝ),
            Real.exp (E.mind.activity.ν*r)*d r)+b) := by
  filter_upwards [own_history_Z_formula E i] with ω hZ hs ht hw
  exact own_reference_error_of_identity E i referenceTarget hreference referenceStart
    hstartRef htargetRef d hd hn t hd0 hb ω hZ hs ht hw

end
end MindFormal.Logic.L82
