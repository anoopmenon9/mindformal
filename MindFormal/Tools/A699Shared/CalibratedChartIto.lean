import MindFormal.Tools.A699Shared.CalibratedExtension
import MindFormal.Tools.A699Shared.CalibratedMismatch
import MindFormal.Tools.A699Shared.ReflectedOriginalIto
import MindFormal.Tools.A699Shared.PredictableSections
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

def calibratedResidual (ν χ α T A x : ℝ) : ℝ :=
  ν * (χ ^ 2 + 2 * ν * x ^ 2) / calibratedAmplitude ν χ α T x ^ 3 * (A - T)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem calibrated_row_energy {H : ℝ≥0} (r : OriginalRow ℱ μ H J)
    (j₀ : J) (τ : Ω → ℝ≥0) (U X : ℝ≥0 → Ω → ℝ) (ν χ α : ℝ)
    (hr : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), r j (t, ω) =
      if t ≤ τ ω then
        if j = j₀ then calibratedAmplitude ν χ α (U t ω) (X t ω) else 0
      else 0) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity r (t, ω) = if t ≤ τ ω then
        calibratedAmplitude ν χ α (U t ω) (X t ω) ^ 2 else 0 := by
  let := Fintype.ofFinite J
  filter_upwards [ae_all_iff.mpr hr] with ω hω
  filter_upwards [ae_all_iff.mpr hω] with t hz
  rw [rowEnergyDensity_eq, tsum_fintype]
  simp_rw [hz]
  split_ifs with ht
  · simp
  · simp

set_option maxHeartbeats 1000000 in
-- The original-row Itô identity carries the constructed smooth chart and stopped coefficients.
/-- The fixed RC7 chart applied to an actual calibrated stopped path.
Takes its original equation, bounded-range physical path, minimal floor,
integrable printed drift and calibrated original-source coefficients.
Constructs the normalized original row and the simultaneous transformed
equation, with the complete-target residual and floor push divided by χ.
The transformed SDE, its loading and its drift cancellation are conclusions.
Sol instantiates the actual path stopped at awareness/enclosure/horizon;
every other native writer and its effect on the target U is retained. -/
theorem calibrated_chart_ito (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (r : OriginalRow ℱ μ H J) (j₀ : J) (τ : Ω → ℝ≥0)
    (c : Ω → ℝ) (A X U K : ℝ≥0 → Ω → ℝ)
    {ν χ α T : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T)
    (hX : ∀ᵐ ω ∂μ, ∀ s, X s ω = c ω + A s ω + rowCont hB H r s ω)
    (hc : Measurable c) (hA : ∀ s, Measurable (A s))
    (hp : IsStronglyPredictable ℱ X) (hXc : ∀ ω, Continuous fun s ↦ X s ω)
    (hb : ∀ᵐ ω ∂μ, IntegrableOn
      (fun s ↦ if s ≤ τ ω then ν * (U s ω - X s ω) else 0) (Ioc 0 H) timeMeasure)
    (hAK : ∀ᵐ ω ∂μ, ∀ s ∈ Icc 0 H, A s ω =
      timePrimitive H (fun t ↦ if t ≤ τ ω then ν * (U t ω - X t ω) else 0) s + K s ω)
    (hKc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ K s ω) (Icc 0 H))
    (hKm : ∀ᵐ ω ∂μ, MonotoneOn (fun s ↦ K s ω) (Icc 0 H))
    (hKf : ∀ᵐ ω ∂μ, ∀ a d : ℝ≥0, a ≤ d → d ≤ H →
      (∀ s ∈ Icc a d, 0 < X s ω) → K a ω = K d ω)
    (hRange : ∀ᵐ ω ∂μ, ∀ s ≤ H, X s ω ∈ Icc 0 α)
    (hU : ∀ᵐ ω ∂μ, ∀ s ≤ H, 0 ≤ U s ω)
    (hr : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), r j (t, ω) =
      if t ≤ τ ω then
        if j = j₀ then calibratedAmplitude ν χ α (U t ω) (X t ω) else 0
      else 0) :
    ∃ rY : OriginalRow ℱ μ H J,
      (∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H), rY j (s, ω) =
        if s ≤ τ ω then if j = j₀ then
          calibratedAmplitude ν χ α (U s ω) (X s ω) /
            calibratedAmplitude ν χ α T (X s ω) else 0 else 0) ∧
      ∀ᵐ ω ∂μ, ∀ s ≤ H,
        calibratedTransform ν χ T (X s ω) - calibratedTransform ν χ T (X 0 ω) =
          (∫ t in Ioc 0 s, if t ≤ τ ω then
            calibratedResidual ν χ α T (U t ω) (X t ω) else 0 ∂timeMeasure) +
          (K s ω - K 0 ω) / χ + rowCont hB H rY s ω := by
  let := Fintype.ofFinite J
  obtain ⟨f, hf, _, hfbound, hfe⟩ := calibrated_smooth_extension hν hα hχ hT
  let C := 1 / Real.sqrt ((χ ^ 2 - 2 * ν * α ^ 2) / 2)
  have hC (s : ℝ≥0) (ω : Ω) : |deriv f (X s ω)| ≤ C := hfbound _
  let rY := scalarItoRow H r hp hf hC
  have hχp := (calibrated_margin hν.le hα hχ).1
  have hdf (x : ℝ) (hx : x ∈ Icc 0 α) :
      deriv f x = 1 / calibratedAmplitude ν χ α T x := by
    rw [(hfe x hx).2.1]
    simp only [calibratedAmplitude, min_eq_left hx.2]
  have hdf0 : deriv f 0 = 1 / χ := by
    rw [hdf 0 ⟨le_rfl, hα⟩]
    simp [calibratedAmplitude, calibratedVariance, min_eq_left hα,
      Real.sqrt_sq hχp.le]
  refine ⟨rY, ?_, ?_⟩
  · intro j
    have hcoeff := original_row_sections (scalarItoRow_coeff H r hp hf hC j)
    have hrow := hr j
    filter_upwards [hcoeff, hrow, hRange] with ω hy hr hx
    filter_upwards [hy, hr, ae_restrict_mem measurableSet_Ioc] with s hy hr hs
    change rY j (s, ω) = _ at hy
    rw [hy, hr, hdf _ (hx s hs.2)]
    split_ifs <;> ring
  · have hi := reflected_original_ito_all hB H r c A X
      (fun t ω ↦ if t ≤ τ ω then ν * (U t ω - X t ω) else 0) K
      hX hc hA hp hXc hb hAK hKc hKm hKf
      (hRange.mono fun ω hω s hs ↦ (hω s hs.2).1) hf hC
    have he := calibrated_row_energy r j₀ τ U X ν χ α hr
    filter_upwards [hi, he, hRange, hU] with ω hi he hx hu s hs
    have heS := ae_mono (Measure.restrict_mono_set timeMeasure (Ioc_subset_Ioc_right hs)) he
    have hI : (∫ t in Ioc 0 s, scalarItoGenerator r f X
        (fun t ω ↦ if t ≤ τ ω then ν * (U t ω - X t ω) else 0) t ω ∂timeMeasure) =
        ∫ t in Ioc 0 s, if t ≤ τ ω then
          calibratedResidual ν χ α T (U t ω) (X t ω) else 0 ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [heS, ae_restrict_mem measurableSet_Ioc] with t het ht
      have hxt := hx t (ht.2.trans hs)
      dsimp only [scalarItoGenerator]
      rw [het, hdf _ hxt, (hfe _ hxt).2.2]
      by_cases hτ : t ≤ τ ω
      · rw [ite_eq_left hτ, ite_eq_left hτ,
          calibrated_amplitude_sq hν.le hα hχ (hu t (ht.2.trans hs)) hxt.1 hxt.2]
        have hg := calibrated_amplitude_bounds hν.le hα hχ hT le_rfl hxt.1
        have hgs := calibrated_amplitude_sq hν.le hα hχ hT hxt.1 hxt.2
        have hg0 : calibratedAmplitude ν χ α T (X t ω) ≠ 0 :=
          (hg.1.trans_le hg.2.1).ne'
        have heq := calibrated_drift_identity ν χ T (U t ω) (X t ω) _ hg0 hgs
        simp only [ite_eq_left hτ, calibratedResidual, calibratedAmplitude,
          min_eq_left hxt.2, one_div_mul_eq_div] at heq ⊢
        convert heq using 1
        ring
      · simp only [ite_eq_right hτ, mul_zero, add_zero]
    have hh := hi s hs
    rw [hI, (hfe _ (hx s hs)).1, (hfe _ (hx 0 (bot_le))).1, hdf0] at hh
    simpa only [one_div_mul_eq_div] using hh

end
end MindFormal.A699Shared
