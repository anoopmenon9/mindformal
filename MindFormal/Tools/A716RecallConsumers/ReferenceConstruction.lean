/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A699Shared.CalibratedReference

/-! The constant-target reference is constructed on the original source. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A699Shared
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

structure ReferenceConstruction (hB : IsBrownianReal B μ) (H : ℝ≥0)
    (ν χ α T x₀ : ℝ) : Prop where
  original : ∀ᵐ ω ∂μ, ∀ t, zeroBrownian hB t ω = B t ω
  equation : let W := zeroBrownian hB
    let hc := zeroBrownian_continuous hB
    let τ := reflectedStopTime (calibratedTransform ν χ T x₀)
      (calibratedLength ν χ T α) H W hc
    ∃ r : OriginalRow (calibratedSourceFiltration hB) μ H Unit,
      (∀ᵐ p ∂predMeasure (calibratedSourceFiltration hB) μ H, r () p =
        if p.1 ≤ τ p.2 then calibratedAmplitude ν χ α T
          (calibratedReference hB ν χ α T x₀ H p.1 p.2) else 0) ∧
      ∀ᵐ ω ∂μ, ∀ s ≤ H, calibratedReference hB ν χ α T x₀ H s ω = x₀ +
        (∫ t in Ioc 0 s, if t ≤ τ ω then
          ν * (T - calibratedReference hB ν χ α T x₀ H t ω) else 0 ∂timeMeasure) +
        calibratedStoppedPush ν χ α T x₀ H W hc s ω +
        rowCont (calibratedSource_brownian hB) H r s ω
  continuous : ∀ ω, Continuous fun t ↦ calibratedReference hB ν χ α T x₀ H t ω
  initial : ∀ ω, calibratedReference hB ν χ α T x₀ H 0 ω = x₀
  push_zero : ∀ ω, calibratedStoppedPush ν χ α T x₀ H
    (zeroBrownian hB) (zeroBrownian_continuous hB) 0 ω = 0
  floor : ∀ ω,
    MonotoneOn (fun t ↦ calibratedStoppedPush ν χ α T x₀ H
      (zeroBrownian hB) (zeroBrownian_continuous hB) t ω) (Icc 0 H) ∧
    ∀ a b : ℝ≥0, a ≤ b → b ≤ H →
      (∀ t ∈ Icc a b, 0 < calibratedReference hB ν χ α T x₀ H t ω) →
      calibratedStoppedPush ν χ α T x₀ H (zeroBrownian hB) (zeroBrownian_continuous hB) a ω =
        calibratedStoppedPush ν χ α T x₀ H (zeroBrownian hB) (zeroBrownian_continuous hB) b ω

theorem construct_reference (hB : IsBrownianReal B μ) (H : ℝ≥0)
    {ν χ α T x₀ : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α) :
    ReferenceConstruction hB H ν χ α T x₀ :=
  ⟨zeroBrownian_original hB, calibrated_reference_sde hB H hν hα hχ hT hx,
    calibratedStopped_continuous hν hα hχ hT hx H _ _,
    calibratedStopped_zero hν hα hχ hT hx H _ _,
    calibratedStoppedPush_zero hν hα hχ hT hx H _ _,
    calibratedStoppedPush_floor hν hα hχ hT hx H _ _⟩

end
end MindFormal.A716RecallConsumers
