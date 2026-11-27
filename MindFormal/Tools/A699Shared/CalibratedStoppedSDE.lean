import MindFormal.Tools.A699Shared.CalibratedStoppedPath
import MindFormal.Tools.A699Shared.ReflectedOriginalIto
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 1000000 in
-- The constructed original row carries dependent stopping and derivative proofs.
/-- Constructs RC7's calibrated diffusion up to its first awareness hit
or the finite horizon, on the original Brownian source. Provides the actual
state-dependent loading row and the simultaneous stopped SDE with drift
ν(T-X) and the minimal zero-floor push. The path, stop and regulator are
explicit constructions, not supplied solutions or passage laws. Sol uses
`calibratedStopped` for the path and its proved continuous/adapted/floor
properties; the survival adapter identifies its physical first hit. -/
theorem calibrated_stopped_sde (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun s ↦ B () s ω) (H : ℝ≥0)
    {ν χ α T x₀ : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α) :
    ∃ r : OriginalRow ℱ μ H Unit,
      (∀ᵐ p ∂predMeasure ℱ μ H, r () p =
        if p.1 ≤ reflectedStopTime (calibratedTransform ν χ T x₀)
            (calibratedLength ν χ T α) H (B ()) hc p.2 then
          calibratedAmplitude ν χ α T (calibratedStopped ν χ α T x₀ H (B ()) hc p.1 p.2)
        else 0) ∧
      ∀ᵐ ω ∂μ, ∀ s ≤ H, calibratedStopped ν χ α T x₀ H (B ()) hc s ω = x₀ +
        (∫ t in Ioc 0 s, if t ≤ reflectedStopTime (calibratedTransform ν χ T x₀)
            (calibratedLength ν χ T α) H (B ()) hc ω then
          ν * (T - calibratedStopped ν χ α T x₀ H (B ()) hc t ω) else 0 ∂timeMeasure) +
        calibratedStoppedPush ν χ α T x₀ H (B ()) hc s ω + rowCont hB H r s ω := by
  let z := calibratedTransform ν χ T x₀
  let l := calibratedLength ν χ T α
  have hz := calibrated_entering_range hν hα hχ hT hx
  have hχp := (calibrated_margin hν.le hα hχ).1
  let R := reflectedStopped z l H (B ()) hc
  let Q := reflectedStoppedPush z l H (B ()) hc
  let τ := reflectedStopTime z l H (B ()) hc
  have hτ := reflectedStopTime_stopping (l := l) hz.1 H (B ()) hc (hB.adapted ())
  let r₀ := stoppedUnitRow (μ := μ) H hτ
  have hRc (ω : Ω) : Continuous fun s ↦ R s ω := reflectedStopped_continuous hz.1 H _ hc ω
  have hRp : IsStronglyPredictable ℱ R :=
    (reflectedStopped_adapted hz.1 H _ hc (hB.adapted ())).isStronglyPredictable_of_leftContinuous
      (fun ω _ ↦ (hRc ω).continuousWithinAt)
  have hQa : StronglyAdapted ℱ Q := reflectedStoppedPush_adapted hz.1 H _ hc (hB.adapted ())
  have hQc (ω : Ω) : Continuous fun s ↦ Q s ω := reflectedStoppedPush_continuous hz.1 H _ hc ω
  have hQf (ω : Ω) := reflectedStoppedPush_floor (l := l) hz.1 H (B ()) hc ω
  let f := calibratedInverse ν χ T
  have hf : ContDiff ℝ 2 f := calibrated_inverse_smooth ν χ T
  have hC (s : ℝ≥0) (ω : Ω) : |deriv f (R s ω)| ≤
      Real.sqrt (2 * ν) * calibratedRadius ν χ T :=
    calibrated_inverse_deriv_bound hν hχp T (R s ω)
  let r := scalarItoRow H r₀ hRp hf hC
  refine ⟨r, ?_, ?_⟩
  · filter_upwards [scalarItoRow_coeff H r₀ hRp hf hC (), stoppedUnitRow_coeff H hτ]
      with p hp hr
    change r () p = _ at hp
    rw [hp]
    change deriv f (R p.1 p.2) * r₀ () p = _
    change r₀ () p = _ at hr
    rw [hr]
    by_cases ht : p.1 ≤ τ p.2
    · rw [ite_eq_left ht, mul_one, ite_eq_left ht]
      exact calibrated_inverse_loading hν hα hχ hT
        (reflectedStopped_range hz.1 hz.2 H (B ()) hc p.1 p.2)
    · rw [ite_eq_right ht, mul_zero, ite_eq_right ht]
  · have hi := reflected_original_ito_all hB H r₀ (fun _ ↦ z) Q R (fun _ _ ↦ 0) Q
      (reflectedStopped_original (l := l) hz.1 H hB hc) measurable_const
      (fun s ↦ ((hQa s).mono (ℱ.le s)).measurable) hRp hRc
      (Eventually.of_forall fun _ ↦ integrable_zero _ _ _)
      (Eventually.of_forall fun ω s _ ↦ by simp [timePrimitive])
      (Eventually.of_forall fun ω ↦ (hQc ω).continuousOn)
      (Eventually.of_forall fun ω ↦ (hQf ω).1)
      (Eventually.of_forall fun ω ↦ (hQf ω).2)
      (Eventually.of_forall fun ω s _ ↦ (reflectedStopped_range hz.1 hz.2 H _ hc s ω).1)
      hf hC
    have hE := stoppedUnitRow_energy_sections (μ := μ) H hτ
    filter_upwards [hi, hE] with ω hi he s hs
    have heS := ae_mono (Measure.restrict_mono_set timeMeasure (Ioc_subset_Ioc_right hs)) he
    have hI : (∫ t in Ioc 0 s, scalarItoGenerator r₀ f R (fun _ _ ↦ 0) t ω ∂timeMeasure) =
        ∫ t in Ioc 0 s, if t ≤ τ ω then
          ν * (T - calibratedStopped ν χ α T x₀ H (B ()) hc t ω) else 0 ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [heS] with t het
      simp only [WithTop.coe_le_coe] at het
      change rowEnergyDensity r₀ (t, ω) = _ at het
      dsimp only [scalarItoGenerator, f]
      rw [calibrated_inverse_second hν.le, het]
      change deriv (calibratedInverse ν χ T) (R t ω) * 0 +
        (1 / 2 : ℝ) * (2 * ν * (T - calibratedInverse ν χ T (R t ω)) *
          (if t ≤ τ ω then 1 else 0)) =
        if t ≤ τ ω then ν * (T - calibratedInverse ν χ T (R t ω)) else 0
      split_ifs <;> ring
    have h0 : f (R 0 ω) = x₀ := calibratedStopped_zero hν hα hχ hT hx H _ hc ω
    have hq0 : Q 0 ω = 0 := reflectedStoppedPush_zero hz.1 H _ hc ω
    have hdf : deriv f 0 = χ := calibrated_inverse_deriv_zero hν hχp T
    have hh := hi s hs
    rw [hI, h0, hq0, sub_zero, hdf] at hh
    change calibratedInverse ν χ T (R s ω) = x₀ + _ + χ * Q s ω + rowCont hB H r s ω
    change f (R s ω) - x₀ = _ at hh
    linarith

end
end MindFormal.A699Shared
