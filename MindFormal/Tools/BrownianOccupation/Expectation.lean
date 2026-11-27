import MindFormal.Tools.BrownianOccupation.ZeroHit
import MindFormal.Tools.BrownianOccupation.Measurability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option linter.style.header false

/-! Finite-window occupation expectations and the integrable
square-root bound for preceding Brownian zeros. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Fubini for finite random-set occupation. Both endpoint-inclusive
sections are retained; boundedness by one supplies integrability. -/
theorem integral_duration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : Set (Ω × ℝ)} (hs : MeasurableSet s) (H : ℝ) :
    (∫ ω, duration {t | (ω, t) ∈ s} H ∂μ) =
      ∫ t in Icc 0 H, μ.real {ω | (ω, t) ∈ s} := by
  let ν : Measure ℝ := volume.restrict (Icc 0 H)
  let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let f : Ω × ℝ → ℝ := s.indicator (fun _ ↦ 1)
  have hm : Measurable f := measurable_const.indicator hs
  have hi : Integrable f (μ.prod ν) := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun p ↦ by by_cases hp : p ∈ s <;> simp [f, hp]
  have hleft (ω) : (∫ t, f (ω, t) ∂ν) = duration {t | (ω, t) ∈ s} H := by
    have hsec : MeasurableSet {t | (ω, t) ∈ s} := hs.preimage measurable_prodMk_left
    change (∫ t in Icc 0 H, {t | (ω, t) ∈ s}.indicator (fun _ ↦ (1 : ℝ)) t) = _
    rw [setIntegral_indicator hsec, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hright (t) : (∫ ω, f (ω, t) ∂μ) = μ.real {ω | (ω, t) ∈ s} := by
    exact integral_indicator_one (hs.preimage measurable_prodMk_right)
  simpa only [hleft, hright] using integral_integral_swap (f := fun ω t ↦ f (ω, t)) hi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Reflection, fresh increments and Fubini give the source's expected
preceding-zero bound, including the truncated initial interval. This
version exposes the measurable continuous representative used internally. -/
theorem integral_zeroTime_le_of_continuous {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    {θ : ℝ≥0} (hθ : 0 < θ) {H : ℝ} (hH : 0 ≤ H) :
    (∫ ω, zeroTime (fun t ↦ B t.toNNReal ω) θ H ∂μ) ≤ θ + 2 * Real.sqrt (θ * H) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let s : Set (Ω × ℝ) := {p | zeroWindow (fun t ↦ B t.toNNReal p.1) θ p.2}
  have hs : MeasurableSet s := measurableSet_zeroWindow hm hc θ
  let p : ℝ → ℝ := fun t ↦ μ.real {ω | (ω, t) ∈ s}
  let f : ℝ → ℝ := (Icc (0 : ℝ) θ).indicator (fun _ ↦ 1)
  let g : ℝ → ℝ := fun t ↦ Real.sqrt θ * t ^ (-1 / 2 : ℝ)
  have hp1 (t) : p t ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (subset_univ {ω | (ω, t) ∈ s})
      (measure_ne_top μ univ)
  have hpm : Measurable p := (measurable_measure_prodMk_right hs).ennreal_toReal
  have hpi : IntegrableOn p (Icc 0 H) := by
    apply (integrableOn_const isCompact_Icc.measure_ne_top (C := (1 : ℝ))).mono'
      hpm.aestronglyMeasurable
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ p t from measureReal_nonneg)]
    exact hp1 t
  have hfi : IntegrableOn f (Icc 0 H) :=
    (integrableOn_const isCompact_Icc.measure_ne_top (C := (1 : ℝ))).indicator measurableSet_Icc
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (Icc 0 H) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hgi : IntegrableOn g (Icc 0 H) := hpow.const_mul _
  have hpg (t : ℝ) (ht : t ∈ Icc 0 H) : p t ≤ f t + g t := by
    have hg0 : 0 ≤ g t := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.1 _)
    by_cases htime : t ≤ (θ : ℝ)
    · have hf : f t = 1 := by
        simp only [f, indicator_of_mem (show t ∈ Icc (0 : ℝ) θ from ⟨ht.1, htime⟩)]
      rw [hf]
      exact (hp1 t).trans (le_add_of_nonneg_right hg0)
    · have htime' : (θ : ℝ) < t := lt_of_not_ge htime
      have hθt : θ ≤ t.toNNReal := (Real.le_toNNReal_iff_coe_le ht.1).mpr htime'.le
      have hbound := zeroWindow_probability_le hB hθ hθt
      rw [Real.coe_toNNReal _ ht.1] at hbound
      have hf : f t = 0 := indicator_of_notMem (fun h ↦ htime h.2) _
      rw [hf, zero_add]
      have hr : t ^ (-1 / 2 : ℝ) = (Real.sqrt t)⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.1, ← Real.sqrt_eq_rpow]
      change p t ≤ _ at hbound
      convert hbound using 1
      rw [Real.sqrt_div θ.coe_nonneg]
      change Real.sqrt θ * t ^ (-1 / 2 : ℝ) = Real.sqrt θ / Real.sqrt t
      rw [hr]
      rfl
  have hfbound : (∫ t in Icc 0 H, f t) ≤ (θ : ℝ) := by
    change (∫ t in Icc 0 H, (Icc (0 : ℝ) θ).indicator (fun _ ↦ (1 : ℝ)) t) ≤ _
    rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    have h := measureReal_mono (μ := volume)
      (inter_subset_right : Icc (0 : ℝ) H ∩ Icc 0 θ ⊆ Icc 0 θ)
      isCompact_Icc.measure_ne_top
    simpa only [Real.volume_real_Icc_of_le θ.coe_nonneg, sub_zero] using h
  have hgint : (∫ t in Icc 0 H, g t) = 2 * Real.sqrt (θ * H) := by
    have he : (∫ t in Icc 0 H, t ^ (-1 / 2 : ℝ)) = 2 * Real.sqrt H := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hH,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
      norm_num
      rw [← Real.sqrt_eq_rpow]
      ring
    change (∫ t in Icc 0 H, Real.sqrt θ * t ^ (-1 / 2 : ℝ)) = _
    rw [integral_const_mul, he, Real.sqrt_mul θ.coe_nonneg]
    ring
  have hmean := integral_duration hs H (μ := μ)
  change (∫ ω, zeroTime (fun t ↦ B t.toNNReal ω) θ H ∂μ) = ∫ t in Icc 0 H, p t at hmean
  rw [hmean]
  calc
    _ ≤ ∫ t in Icc 0 H, f t + g t := setIntegral_mono_on hpi (hfi.add hgi) measurableSet_Icc hpg
    _ = (∫ t in Icc 0 H, f t) + ∫ t in Icc 0 H, g t := integral_add hfi hgi
    _ ≤ θ + 2 * Real.sqrt (θ * H) := by rw [hgint]; exact add_le_add hfbound le_rfl

/-- Finite-window Brownian zero occupation is integrable, with its
actual nonnegative finite-window bound. -/
theorem integrable_zeroTime {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (θ : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    Integrable (fun ω ↦ zeroTime (fun t ↦ B t.toNNReal ω) θ H) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  apply (integrable_const H).mono' (aemeasurable_zeroTime hB θ H).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ zeroTime (fun t ↦ B t.toNNReal ω) θ H
    from duration_nonneg _ _)]
  exact duration_le hH

/-- The expected preceding-zero error is at most `θ+2 sqrt(θ H)` for
every standard Brownian realization and every nonnegative real horizon.
The a.s. continuous modification is removed by simultaneous path equality. -/
theorem integral_zeroTime_le {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {θ : ℝ≥0} (hθ : 0 < θ) {H : ℝ} (hH : 0 ≤ H) :
    (∫ ω, zeroTime (fun t ↦ B t.toNNReal ω) θ H ∂μ) ≤ θ + 2 * Real.sqrt (θ * H) := by
  have h := integral_zeroTime_le_of_continuous hB.toIsPreBrownianReal.isBrownianReal_mk
    hB.toIsPreBrownianReal.measurable_mk hB.toIsPreBrownianReal.continuous_mk hθ hH
  apply (integral_congr_ae ?_).trans_le h
  filter_upwards [hB.mk_ae_forall_eq] with ω hω
  simp only [hω]

end
end MindFormal.BrownianOccupation
