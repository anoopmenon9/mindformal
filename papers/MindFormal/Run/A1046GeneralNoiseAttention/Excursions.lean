/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1046GeneralNoiseAttention.Excursions
import MindFormal.Tools.A716RecallConsumers.TimeShiftBrownian
import MindFormal.Run.A1046GeneralNoiseAttention.MomentIto
set_option linter.style.header false
set_option linter.style.longLine false

/-! The stopped estimate on the original drivers of a general NoiseExperiment.
The representation below specifies predictable original coefficients, not a supplied corridor
or success probability. Stopped bounded rows are L² even when the unstopped rows are not.
The constructed total run is identified on its own probability-one construction event.
-/

namespace MindFormal.A1046GeneralNoiseAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration A716RecallConsumers
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J D : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] [Fintype D]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- Native original coefficients on an elapsed window, already stopped at a localization
exit. Only these finitely many rows are specified; all other noises and writers stay live.
`original` identifies the primitive noise integral. It grants neither an excursion bound
nor a no-exit event. -/
structure OriginalWindow (E : NoiseExperiment Ω N n T Λ J 𝒩) (s H : ℝ≥0)
    (c : D → CoordinateIndex (Fin N) n T Λ) where
  coefficient : D → J → Lp ℝ 2 (predMeasure (elapsedFiltration E.ground.filtration s) E.ground.μ H)
  exit : Ω → WithTop ℝ≥0
  stopping : IsStoppingTime (elapsedFiltration E.ground.filtration s) exit
  original : ∀ᵐ ω ∂E.ground.μ, ∀ d, ∀ r ≤ H,
    stoppedProcess (fun t ω ↦ (𝒩.driver E.noise).path (s + t) ω (c d) -
      (𝒩.driver E.noise).path s ω (c d)) exit r ω =
        itoVecCont (elapsedBrownian E.ground.brownian s) H (coefficient d) r ω

/-- Stopped original coefficients with bounded norms give the full simultaneous confidence
bound on a general native run. No loading row is required to be constant. -/
theorem native_stopped_excursions (E : NoiseExperiment Ω N n T Λ J 𝒩) (s H : ℝ≥0)
    (c : D → CoordinateIndex (Fin N) n T Λ) (W : OriginalWindow E s H c)
    (h G : D → ℝ) (hh : ∀ d, 0 < h d) (hG : ∀ d, 0 < G d)
    (hbound : ∀ d, ∀ᵐ z ∂predMeasure (elapsedFiltration E.ground.filtration s) E.ground.μ H,
      ∑ j, (W.coefficient d j z) ^ 2 ≤ G d ^ 2) :
    1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
      E.ground.μ.real {ω | ∀ d, ∀ r ≤ H,
        |stoppedProcess (fun t ω ↦
          (E.data.toPhysicalNoiseData.globalData ω).driver (s + t) (c d) -
          (E.data.toPhysicalNoiseData.globalData ω).driver s (c d)) W.exit r ω| < h d} := by
  have hb := bounded_excursions (elapsed_brownian (groundBasis E) s) H
    W.coefficient h G hh hG hbound
  apply hb.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [W.original, physicalBrownian_good_ae E.data.toPhysicalNoiseData]
    with ω ho hg hω d r hr
  have he : stoppedProcess (fun t ω ↦
      (E.data.toPhysicalNoiseData.globalData ω).driver (s + t) (c d) -
      (E.data.toPhysicalNoiseData.globalData ω).driver s (c d)) W.exit r ω =
      itoVecCont (elapsedBrownian E.ground.brownian s) H (W.coefficient d) r ω := by
    change (E.data.toPhysicalNoiseData.globalData ω).driver
      (s + (min (r : WithTop ℝ≥0) (W.exit ω)).untopA) (c d) -
      (E.data.toPhysicalNoiseData.globalData ω).driver s (c d) = _
    rw [primitive_driver E hg, primitive_driver E hg]
    exact ho d r hr
  rw [he]
  exact hω d r hr

/-- The actual, unstopped native innovation corridor pays the localization exit as well
as the simultaneous martingale excursions. A global bound takes exit equal to infinity. -/
theorem native_excursions (E : NoiseExperiment Ω N n T Λ J 𝒩) (s H : ℝ≥0)
    (c : D → CoordinateIndex (Fin N) n T Λ) (W : OriginalWindow E s H c)
    (h G : D → ℝ) (hh : ∀ d, 0 < h d) (hG : ∀ d, 0 < G d)
    (hbound : ∀ d, ∀ᵐ z ∂predMeasure (elapsedFiltration E.ground.filtration s) E.ground.μ H,
      ∑ j, (W.coefficient d j z) ^ 2 ≤ G d ^ 2) :
    max 0 (1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) -
      E.ground.μ.real {ω | W.exit ω < H}) ≤
      E.ground.μ.real {ω | ∀ d, ∀ r ≤ H,
        |(E.data.toPhysicalNoiseData.globalData ω).driver (s + r) (c d) -
          (E.data.toPhysicalNoiseData.globalData ω).driver s (c d)| < h d} := by
  have hb := native_stopped_excursions E s H c W h G hh hG hbound
  apply max_le measureReal_nonneg
  have hs : {ω | ∀ d, ∀ r ≤ H,
      |stoppedProcess (fun t ω ↦
        (E.data.toPhysicalNoiseData.globalData ω).driver (s + t) (c d) -
        (E.data.toPhysicalNoiseData.globalData ω).driver s (c d)) W.exit r ω| < h d} ⊆
      {ω | ∀ d, ∀ r ≤ H,
        |(E.data.toPhysicalNoiseData.globalData ω).driver (s + r) (c d) -
          (E.data.toPhysicalNoiseData.globalData ω).driver s (c d)| < h d} ∪
        {ω | W.exit ω < H} := by
    intro ω hω
    by_cases hno : (H : WithTop ℝ≥0) ≤ W.exit ω
    · left
      intro d r hr
      have hle : (r : WithTop ℝ≥0) ≤ W.exit ω := (WithTop.coe_le_coe.mpr hr).trans hno
      simpa only [stoppedProcess_eq_of_le hle] using hω d r hr
    · exact Or.inr (not_le.mp hno)
  have hm := (measureReal_mono (μ := E.ground.μ) hs
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith

end
end MindFormal.A1046GeneralNoiseAttention
