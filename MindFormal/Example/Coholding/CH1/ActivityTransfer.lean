import MindFormal.Example.Coholding.CH1.TargetTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1.14: recover the initial activity deficit using the exact complete
reference's target convolution. The actual reflection is paid by CH1.11;
the reference's nonnegative target makes its own floor regulator inactive. -/
namespace MindFormal.CoholdingCH1.Transfer
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}

def actualActivity (_B : FullComparison E H) (b : Bool) (i : Fin N) (ω : Ω) (t : ℝ) : ℝ :=
  mindActivity (((E b).supportHistory ω).state t) i

def referenceActivityAt (B : FullComparison E H) (b : Bool) (i : Fin N) (ω : Ω) (t : ℝ) : ℝ :=
  mindActivity ((B.reference b ω).path.IccExtend H.coe_nonneg t) i

def actualActivityGap (B : FullComparison E H) (i : Fin N) (ω : Ω) (t : ℝ) : ℝ :=
  actualActivity B true i ω t-actualActivity B false i ω t

def referenceActivityGap (B : FullComparison E H) (i : Fin N) (ω : Ω) (t : ℝ) : ℝ :=
  referenceActivityAt B true i ω t-referenceActivityAt B false i ω t

namespace FullComparison
variable {B : FullComparison E H}

theorem activity_coordinate_error (B : FullComparison E H) {ω : Ω} (hout : B.Outcome ω)
    (b : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    |actualActivity B b i ω t-referenceActivityAt B b i ω t| ≤ B.stateError := by
  have he := (norm_le_pi_norm (((E b).supportHistory ω).state t-
    (B.reference b ω).path ⟨t,ht⟩) (.inr (.inl i))).trans ((hout b).2.1 ⟨t,ht⟩).1
  change |((E b).supportHistory ω).state t (.inr (.inl i))-
    ((B.reference b ω).path.IccExtend H.coe_nonneg t) (.inr (.inl i))| ≤ B.stateError
  rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem H.coe_nonneg _ ht]
  exact he

theorem activity_gap_error (B : FullComparison E H) {ω : Ω} (hout : B.Outcome ω)
    (i : Fin N) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    |actualActivityGap B i ω t-referenceActivityGap B i ω t| ≤ 2*B.stateError := by
  have ha := B.activity_coordinate_error hout true i t ht
  have hb := B.activity_coordinate_error hout false i t ht
  calc
    _ = |(actualActivity B true i ω t-referenceActivityAt B true i ω t)+
        -(actualActivity B false i ω t-referenceActivityAt B false i ω t)| := by
      congr 1
      unfold actualActivityGap referenceActivityGap
      ring
    _ ≤ |actualActivity B true i ω t-referenceActivityAt B true i ω t|+
        |-(actualActivity B false i ω t-referenceActivityAt B false i ω t)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith

/-- Subtract the two exact complete reference equations at a restart.
The relation/value/trace dynamics enter their targets and remain active. -/
theorem activity_difference_shift (B : FullComparison E H)
    (same_rate : (E false).mind.drift.activity.ν = (E true).mind.drift.activity.ν)
    (i : Fin N) (ω : Ω) {c t : ℝ} (hc : 0 ≤ c) (hct : c ≤ t) (ht : t ≤ H) :
    referenceActivityGap B i ω t =
      Real.exp (-(E true).mind.drift.activity.ν*(t-c))*referenceActivityGap B i ω c+
      (E true).mind.drift.activity.ν * ∫ s in c..t,
        Real.exp (-(E true).mind.drift.activity.ν*(t-s))*referenceGap B i ω s := by
  let ν := (E true).mind.drift.activity.ν
  have hi b : IntervalIntegrable (fun s ↦ Real.exp (-ν*(t-s))*(B.reference b ω).target i s)
      volume c t := by
    have hT := (learningReference_target_integrable (B.reference b ω) i).mono_set (by
      rw [uIcc_of_le hct,uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc hc ht)
    exact hT.continuousOn_mul (by fun_prop)
  have hlin : (∫ s in c..t, Real.exp (-ν*(t-s))*referenceGap B i ω s) =
      (∫ s in c..t, Real.exp (-ν*(t-s))*(B.reference true ω).target i s)-
      (∫ s in c..t, Real.exp (-ν*(t-s))*(B.reference false ω).target i s) := by
    have hf : (fun s ↦ Real.exp (-ν*(t-s))*referenceGap B i ω s) =
        fun s ↦ Real.exp (-ν*(t-s))*(B.reference true ω).target i s-
          Real.exp (-ν*(t-s))*(B.reference false ω).target i s := by
      funext s
      unfold referenceGap
      ring
    rw [hf,intervalIntegral.integral_sub (hi true) (hi false)]
  have h₀ := learningReference_activity_shift (B.reference false ω) i hc hct ht
  have h₁ := learningReference_activity_shift (B.reference true ω) i hc hct ht
  rw [same_rate] at h₀
  change referenceActivityAt B false i ω t =
    Real.exp (-ν*(t-c))*referenceActivityAt B false i ω c+
      ν * ∫ s in c..t, Real.exp (-ν*(t-s))*(B.reference false ω).target i s at h₀
  change referenceActivityAt B true i ω t =
    Real.exp (-ν*(t-c))*referenceActivityAt B true i ω c+
      ν * ∫ s in c..t, Real.exp (-ν*(t-s))*(B.reference true ω).target i s at h₁
  change referenceActivityGap B i ω t = Real.exp (-ν*(t-c))*referenceActivityGap B i ω c+
    ν * ∫ s in c..t, Real.exp (-ν*(t-s))*referenceGap B i ω s
  rw [hlin]
  unfold referenceActivityGap
  rw [h₀,h₁]
  ring

/-- Solve I's difference inequality after a reference deficit -D. -/
theorem activity_deficit_bound (B : FullComparison E H)
    (same_rate : (E false).mind.drift.activity.ν = (E true).mind.drift.activity.ν)
    (i : Fin N) (ω : Ω) {c t D d : ℝ} (hc : 0 ≤ c) (hct : c ≤ t) (ht : t ≤ H)
    (hstart : referenceActivityGap B i ω c = -D)
    (hlower : ∀ s ∈ Ioc c t, d ≤ referenceGap B i ω s) :
    d-(D+d)*Real.exp (-(E true).mind.drift.activity.ν*(t-c)) ≤ referenceActivityGap B i ω t := by
  let ν := (E true).mind.drift.activity.ν
  have hT b := (learningReference_target_integrable (B.reference b ω) i).mono_set (by
    rw [uIcc_of_le hct,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc hc ht)
  have hdiff : IntervalIntegrable (referenceGap B i ω) volume c t := (hT true).sub (hT false)
  have hec : Continuous (fun s : ℝ ↦ Real.exp (-ν*(t-s))) := by fun_prop
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hct
    ((hec.mul continuous_const).intervalIntegrable c t)
    (hdiff.continuousOn_mul hec.continuousOn)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hlower s ⟨hs.1,hs.2.le⟩) (Real.exp_pos _).le)
  have hmul := mul_le_mul_of_nonneg_left hi (E true).mind.drift.activity.ν_pos.le
  have hexp := exp_decay_integral ν c t
  change ν*(∫ s in c..t, Real.exp (-ν*(t-s))*d) ≤
    ν*(∫ s in c..t, Real.exp (-ν*(t-s))*referenceGap B i ω s) at hmul
  rw [intervalIntegral.integral_mul_const] at hmul
  have hvalue : ν*((∫ s in c..t, Real.exp (-ν*(t-s)))*d) =
      d*(1-Real.exp (-ν*(t-c))) := by linear_combination d*hexp
  rw [hvalue] at hmul
  rw [B.activity_difference_shift same_rate i ω hc hct ht,hstart]
  change d-(D+d)*Real.exp (-ν*(t-c)) ≤ Real.exp (-ν*(t-c))*(-D)+
    ν*(∫ s in c..t, Real.exp (-ν*(t-s))*referenceGap B i ω s)
  nlinarith

end FullComparison

/-- The printed logarithmic duration is sufficient to leave more than
twice the full state error after paying the original deficit. -/
theorem recovery_margin {ν D d error duration : ℝ} (hν : 0 < ν) (hD : 0 ≤ D)
    (he : 0 ≤ error) (hd : 2*error < d)
    (hwait : ν⁻¹*Real.log ((D+d)/(d-2*error)) < duration) :
    2*error < d-(D+d)*Real.exp (-ν*duration) := by
  have hnum : 0 < D+d := by linarith
  have hden : 0 < d-2*error := by linarith
  have hlog : Real.log ((D+d)/(d-2*error)) < ν*duration := by
    have h := mul_lt_mul_of_pos_left hwait hν
    simpa only [← mul_assoc,mul_inv_cancel₀ hν.ne',one_mul] using h
  have hneg : -ν*duration < Real.log ((d-2*error)/(D+d)) := by
    rw [Real.log_div hden.ne' hnum.ne',Real.log_div hnum.ne' hden.ne'] at *
    linarith
  have hexp := Real.exp_lt_exp.mpr hneg
  rw [Real.exp_log (div_pos hden hnum)] at hexp
  have hmul := (lt_div_iff₀ hnum).mp hexp
  nlinarith

namespace FullComparison
variable {B : FullComparison E H}

def Recovery (B : FullComparison E H) (i : Fin N) (ω : Ω) : Prop :=
  ∀ c t D d : ℝ, 0 ≤ c → c ≤ t → t ≤ H → 0 ≤ D → 2*B.stateError < d →
    referenceActivityGap B i ω c = -D →
    (∀ s ∈ Ioc c t, d ≤ referenceGap B i ω s) →
    (E true).mind.drift.activity.ν⁻¹*Real.log ((D+d)/(d-2*B.stateError)) < t-c →
      0 < actualActivityGap B i ω t

def IntegratedRecovery (B : FullComparison E H) (i : Fin N) (ω : Ω) : Prop :=
  ∀ c t : ℝ, 0 ≤ c → c ≤ t → t ≤ H →
    2*B.stateError < Real.exp (-(E true).mind.drift.activity.ν*(t-c))*referenceActivityGap B i ω c+
      (E true).mind.drift.activity.ν * ∫ s in c..t,
        Real.exp (-(E true).mind.drift.activity.ν*(t-s))*referenceGap B i ω s →
    0 < actualActivityGap B i ω t

def AwarenessClearance (B : FullComparison E H) (i : Fin N) (ω : Ω) : Prop :=
  ∀ t α : ℝ, t ∈ Icc 0 (H : ℝ) →
    α+B.stateError < referenceActivityAt B true i ω t →
    referenceActivityAt B false i ω t < α-B.stateError →
    α < actualActivity B true i ω t ∧ actualActivity B false i ω t < α

/-- Full CH1.14, on a measurable event constructed at CH1.11's unchanged
price. Both the logarithmic deficit-recovery test and the exact integrated
target test apply. Awareness additionally requires its own two clearances. -/
theorem activity_event (B : FullComparison E H)
    (same_rate : (E false).mind.drift.activity.ν = (E true).mind.drift.activity.ν)
    (i : Fin N) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.probabilityError ≤ (E false).ground.μ.real good ∧
      ∀ ω ∈ good, B.Outcome ω ∧
        (∀ t ∈ Icc 0 (H : ℝ),
          |actualActivityGap B i ω t-referenceActivityGap B i ω t| ≤ 2*B.stateError) ∧
        B.Recovery i ω ∧ B.IntegratedRecovery i ω ∧ B.AwarenessClearance i ω := by
  obtain ⟨good,hm,hs,hp,hg⟩ := B.finite_event
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  have hout := hg ω hω
  refine ⟨hout,fun t ht ↦ B.activity_gap_error hout i t ht,?_,?_,?_⟩
  · intro c t D d hc hct ht hD hd hstart hlower hwait
    have href := B.activity_deficit_bound same_rate i ω hc hct ht hstart hlower
    have hmargin := recovery_margin (E true).mind.drift.activity.ν_pos hD B.stateError_nonneg hd hwait
    have he := B.activity_gap_error hout i t ⟨hc.trans hct,ht⟩
    linarith [(abs_le.mp he).1]
  · intro c t hc hct ht hmargin
    rw [← B.activity_difference_shift same_rate i ω hc hct ht] at hmargin
    have he := B.activity_gap_error hout i t ⟨hc.trans hct,ht⟩
    linarith [(abs_le.mp he).1]
  · intro t α ht h₁ h₀
    have he₁ := B.activity_coordinate_error hout true i t ht
    have he₀ := B.activity_coordinate_error hout false i t ht
    exact ⟨by linarith [(abs_le.mp he₁).1],by linarith [(abs_le.mp he₀).2]⟩

end FullComparison
end
end MindFormal.CoholdingCH1.Transfer
