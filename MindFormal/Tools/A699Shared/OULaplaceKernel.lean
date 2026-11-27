import MindFormal.Tools.A699Shared.OUGaussianWindow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

/-- Exact endpoint rescaling of SI5 on a fixed interval above the target. -/
def ouEndpointKernel (ν T α a q u : ℝ) : ℝ :=
  (Icc 0 (q ^ 2 * (α - a))).indicator
    (fun v ↦ Real.exp (-2 * ν * (α - T) * v + ν * v ^ 2 / q ^ 2) *
      ouGaussianWindow ν T (α - T) q v) u

def ouEndpointLimit (ν T α u : ℝ) : ℝ :=
  (Ici 0).indicator
    (fun v ↦ Real.exp (-2 * ν * (α - T) * v) * ouGaussianLimit ν T) u

def ouEndpointBound (ν T α u : ℝ) : ℝ :=
  (Ici 0).indicator
    (fun v ↦ Real.exp (-ν * (α - T) * v) * Real.sqrt (Real.pi / ν)) u

theorem ouEndpointKernel_measurable (ν T α a q : ℝ) :
    Measurable (ouEndpointKernel ν T α a q) := by
  apply Measurable.indicator _ measurableSet_Icc
  exact (show Continuous (fun v : ℝ ↦ Real.exp
    (-2 * ν * (α - T) * v + ν * v ^ 2 / q ^ 2)) by fun_prop).measurable.mul
    (ouGaussianWindow_continuous ν T (α - T) q).measurable

theorem ouEndpointKernel_bound {ν T α a q : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hTa : T ≤ a) (hq : 0 < q) (u : ℝ) :
    ‖ouEndpointKernel ν T α a q u‖ ≤ ouEndpointBound ν T α u := by
  by_cases hu : u ∈ Icc 0 (q ^ 2 * (α - a))
  · have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
    have hends : -(q * T) ≤ q * (α - T) - u / q := by
      have hau : u ≤ q ^ 2 * α := by
        nlinarith [hu.2, mul_nonneg hq2.le (hT.trans hTa)]
      have hh : u / q ≤ q * α := (div_le_iff₀ hq).mpr (by nlinarith [hau])
      linarith
    have hm := ouGaussianWindow_bounds hν hends
    have he : -2 * ν * (α - T) * u + ν * u ^ 2 / q ^ 2 ≤
        -ν * (α - T) * u := by
      have huq : u ≤ q ^ 2 * (α - T) := by
        nlinarith [hu.2, mul_nonneg hq2.le (sub_nonneg.mpr hTa)]
      have hs : u ^ 2 ≤ (α - T) * u * q ^ 2 := by
        nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr huq)]
      have hh : ν * u ^ 2 / q ^ 2 ≤ ν * (α - T) * u :=
        (div_le_iff₀ hq2).mpr (by nlinarith [mul_le_mul_of_nonneg_left hs hν.le])
      linarith
    rw [ouEndpointKernel, indicator_of_mem hu, ouEndpointBound,
      indicator_of_mem (show u ∈ Ici (0 : ℝ) from hu.1), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hm.1)]
    exact mul_le_mul (Real.exp_le_exp.mpr he) hm.2 hm.1 (Real.exp_pos _).le
  · rw [ouEndpointKernel, indicator_of_notMem hu, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) _

theorem ouEndpointBound_integrable {ν T α : ℝ} (hν : 0 < ν) (hα : T < α) :
    Integrable (ouEndpointBound ν T α) := by
  have he : IntegrableOn (fun u : ℝ ↦ Real.exp (-ν * (α - T) * u)) (Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (by nlinarith [mul_pos hν (sub_pos.mpr hα)]) 0)
  exact (integrable_indicator_iff measurableSet_Ici).mpr
    (he.mul_const (Real.sqrt (Real.pi / ν)))

/-- The rescaled integrand has its full/half Gaussian endpoint limit.
Its expanding integration interval is handled before taking the integral. -/
theorem ouEndpointKernel_tendsto {ν T α a : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hα : T < α) (ha : a < α) (u : ℝ) :
    Tendsto (fun q ↦ ouEndpointKernel ν T α a q u) atTop
      (𝓝 (ouEndpointLimit ν T α u)) := by
  by_cases hu : 0 ≤ u
  · have hpow : Tendsto (fun q : ℝ ↦ q ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have hb : ∀ᶠ q : ℝ in atTop, u ≤ q ^ 2 * (α - a) :=
      ((tendsto_mul_const_atTop_of_pos (sub_pos.mpr ha)).2 hpow).eventually
        (eventually_ge_atTop u)
    have he : Tendsto (fun q : ℝ ↦ Real.exp
        (-2 * ν * (α - T) * u + ν * u ^ 2 / q ^ 2)) atTop
          (𝓝 (Real.exp (-2 * ν * (α - T) * u))) := by
      have hh := (tendsto_const_nhds (x := -2 * ν * (α - T) * u)).add
        (hpow.const_div_atTop (ν * u ^ 2))
      simpa only [add_zero, Function.comp_def] using
        Real.continuous_exp.continuousAt.tendsto.comp hh
    have ht := he.mul (ouGaussianWindow_tendsto hν hT (sub_pos.mpr hα) u)
    rw [ouEndpointLimit, indicator_of_mem (show u ∈ Ici (0 : ℝ) from hu)]
    apply ht.congr'
    filter_upwards [hb] with q hq
    dsimp only [ouEndpointKernel]
    rw [indicator_of_mem (show u ∈ Icc 0 (q ^ 2 * (α - a)) from ⟨hu, hq⟩)]
  · have he (q : ℝ) : ouEndpointKernel ν T α a q u = 0 :=
      indicator_of_notMem (fun h ↦ hu h.1) _
    simpa only [he, ouEndpointLimit,
      indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))

/-- Dominated convergence for the actual endpoint kernel. The majorant
is integrable and uniform in inverse noise, and includes both Gaussian
branches without postulating an asymptotic passage law. -/
theorem ouEndpointIntegral_tendsto {ν T α a : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hTa : T ≤ a) (ha : a < α) :
    Tendsto (fun q ↦ ∫ u, ouEndpointKernel ν T α a q u) atTop
      (𝓝 (∫ u, ouEndpointLimit ν T α u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (ouEndpointBound ν T α)
    (Eventually.of_forall fun q ↦ (ouEndpointKernel_measurable ν T α a q).aestronglyMeasurable)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact Eventually.of_forall (ouEndpointKernel_bound hν hT hTa hq)
  · exact ouEndpointBound_integrable hν (hTa.trans_lt ha)
  · exact Eventually.of_forall (ouEndpointKernel_tendsto hν hT (hTa.trans_lt ha) ha)

theorem ouEndpointLimit_integral {ν T α : ℝ} (hν : 0 < ν) (hα : T < α) :
    (∫ u, ouEndpointLimit ν T α u) = ouGaussianLimit ν T / (2 * ν * (α - T)) := by
  simp only [ouEndpointLimit]
  rw [integral_indicator measurableSet_Ici, integral_mul_const,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by
      nlinarith [mul_pos hν (sub_pos.mpr hα)])]
  simp only [mul_zero, Real.exp_zero]
  field_simp

end
end MindFormal.A699Shared
