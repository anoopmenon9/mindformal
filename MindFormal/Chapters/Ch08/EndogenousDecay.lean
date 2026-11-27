import MindFormal.Chapters.Ch08.EndogenousBankBound

set_option linter.style.header false
set_option linter.style.whitespace false

/-! H7b's stable convolution at the source's L1 forcing scope. These
are reference estimates; no assertion about an infinite noisy native run
is made. In particular integrability is not replaced by a pointwise
exponential decay assumption. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rank-one stable component's causal forcing kernel, extended
by zero after the observation time. The extension permits a single
dominating L1 function on the entire half-line. -/
def endogenousDecayKernel (chi t s : ℝ) (f : ℝ → E) : E :=
  (Iic t).indicator (fun s ↦ Real.exp (-chi*(t-s)) • f s) s

theorem endogenous_decay_kernel_bound {chi t s : ℝ} (hc : 0 ≤ chi) (f : ℝ → E) :
    ‖endogenousDecayKernel chi t s f‖ ≤ ‖f s‖ := by
  by_cases hs : s ≤ t
  · rw [endogenousDecayKernel,indicator_of_mem (show s ∈ Iic t from hs),norm_smul,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have h : Real.exp (-chi*(t-s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (f s))
  · simp [endogenousDecayKernel,hs]

theorem endogenous_decay_kernel_integrable {chi : ℝ} (hc : 0 ≤ chi)
    (f : ℝ → E) (hf : IntegrableOn f (Ici 0)) (t : ℝ) :
    IntegrableOn (fun s ↦ endogenousDecayKernel chi t s f) (Ici 0) := by
  apply hf.norm.mono'
  · have hc : Continuous (fun s : ℝ ↦ Real.exp (-chi*(t-s))) := by fun_prop
    have hm := hc.aestronglyMeasurable.smul hf.aestronglyMeasurable
    exact hm.indicator measurableSet_Iic
  · exact Eventually.of_forall fun s ↦ endogenous_decay_kernel_bound hc f

/-- Every fixed past forcing contribution decays, including s=0. -/
theorem endogenous_decay_kernel_tendsto {chi : ℝ} (hc : 0 < chi)
    (f : ℝ → E) (s : ℝ) :
    Tendsto (fun t ↦ endogenousDecayKernel chi t s f) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ -chi*(t-s)) atTop atBot :=
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id).const_mul_atTop_of_neg
      (neg_neg_of_pos hc) |>.congr (by intro t; simp [sub_eq_add_neg])
  have h := (Real.tendsto_exp_atBot.comp hlin).smul_const (f s)
  simp only [zero_smul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  simp [endogenousDecayKernel,ht]

/-- H7b's stable convolution tends to zero for the actual derived
integrable defect. This is valid without a forcing rate or stationarity. -/
theorem endogenous_decay_integral_tendsto {chi : ℝ} (hc : 0 < chi)
    (f : ℝ → E) (hf : IntegrableOn f (Ici 0)) :
    Tendsto (fun t ↦ ∫ s in Ici (0:ℝ),endogenousDecayKernel chi t s f)
      atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
    (Eventually.of_forall fun t ↦
      (endogenous_decay_kernel_integrable hc.le f hf t).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      endogenous_decay_kernel_bound hc.le f)
    hf.norm (Eventually.of_forall fun s ↦ endogenous_decay_kernel_tendsto hc f s)
  simpa using h

/-- The causal half-line formulation is exactly the source's finite
interval convolution. Negative observation times are deliberately excluded. -/
theorem endogenous_decay_integral_eq {chi t : ℝ} (ht : 0 ≤ t) (f : ℝ → E) :
    (∫ s in Ici (0:ℝ),endogenousDecayKernel chi t s f) =
      ∫ s in (0:ℝ)..t,Real.exp (-chi*(t-s)) • f s := by
  change (∫ s in Ici (0:ℝ),(Iic t).indicator
    (fun s ↦ Real.exp (-chi*(t-s)) • f s) s) = _
  rw [integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  rw [intervalIntegral.integral_of_le ht]
  have hs : Iic t ∩ Ici (0:ℝ) = Icc 0 t := by ext s; simp [and_comm]
  rw [hs]
  exact integral_Icc_eq_integral_Ioc

theorem endogenous_stable_convolution_tendsto {chi : ℝ} (hc : 0 < chi)
    (f : ℝ → E) (hf : IntegrableOn f (Ici 0)) :
    Tendsto (fun t ↦ ∫ s in (0:ℝ)..t,Real.exp (-chi*(t-s)) • f s)
      atTop (𝓝 0) := by
  apply (endogenous_decay_integral_tendsto hc f hf).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact endogenous_decay_integral_eq ht f

/-- The complete stable component, including an arbitrary entering
component, tends to zero. No zero-bank preparation is required. -/
theorem endogenous_stable_component_tendsto {chi : ℝ} (hc : 0 < chi)
    (a : E) (f : ℝ → E) (hf : IntegrableOn f (Ici 0)) :
    Tendsto (fun t ↦ Real.exp (-chi*t) • a+
      ∫ s in (0:ℝ)..t,Real.exp (-chi*(t-s)) • f s) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ -chi*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)
  have h := ((Real.tendsto_exp_atBot.comp hlin).smul_const a).add
    (endogenous_stable_convolution_tendsto hc f hf)
  simpa using h

omit [NormedSpace ℝ E] in
/-- The tail term in H7b vanishes on its own; it is not absorbed into
an unjustified exponential estimate. -/
theorem endogenous_forcing_tail_tendsto (f : ℝ → E) :
    Tendsto (fun t : ℝ ↦ ∫ s in Ici t,‖f s‖) atTop (𝓝 0) :=
  tendsto_integral_Ici_zero tendsto_id

/-- The resonant forcing convolution is t exp(-chi t), with no
division by a vanishing difference of rates. This identity is purely
algebraic and remains valid at t=0. -/
theorem endogenous_resonant_convolution (chi B t : ℝ) :
    (∫ s in (0:ℝ)..t,Real.exp (-chi*(t-s))*(B*Real.exp (-chi*s))) =
      B*t*Real.exp (-chi*t) := by
  have he (s : ℝ) : Real.exp (-chi*(t-s))*(B*Real.exp (-chi*s)) =
      B*Real.exp (-chi*t) := by
    calc
      _ = B*(Real.exp (-chi*(t-s))*Real.exp (-chi*s)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  simp_rw [he]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

end
end MindFormal
