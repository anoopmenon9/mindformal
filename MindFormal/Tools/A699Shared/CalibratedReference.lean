import MindFormal.Tools.A699Shared.CalibratedStoppedSDE
import MindFormal.Tools.A699Shared.CalibratedEndpoints
import MindFormal.Tools.A699Shared.ZeroBrownian
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

def calibratedSourceFiltration (hB : IsBrownianReal B μ) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (zeroBrownian hB) (fun t ↦ (zeroBrownian_measurable hB t).stronglyMeasurable)

omit [IsProbabilityMeasure μ] in
theorem calibratedSource_brownian (hB : IsBrownianReal B μ) :
    BrownianFiltration μ (calibratedSourceFiltration hB) (fun _ : Unit ↦ zeroBrownian hB) :=
  BrownianFiltration.singleton_natural (zeroBrownian_law hB) (zeroBrownian_measurable hB)

/-- Explicit construction from any original standard Brownian source,
without an extra everywhere-continuity or completed-filtration assumption.
The version agrees with that source at all times almost surely. The
reference is stopped only at its awareness hit or deadline, which suffices
for its first-passage read; the native transfer never freezes the actual run. -/
def calibratedReference (hB : IsBrownianReal B μ) (ν χ α T x₀ : ℝ)
    (H : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  calibratedStopped ν χ α T x₀ H (zeroBrownian hB) (zeroBrownian_continuous hB)

/-- Constructs the state-dependent original integral and the physical
zero-floor regulator for the reference up to first awareness. All rows
and the stopped drift are conclusions. No stochastic solution or successful
passage formula is supplied. -/
theorem calibrated_reference_sde (hB : IsBrownianReal B μ) (H : ℝ≥0)
    {ν χ α T x₀ : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α) :
    let W := zeroBrownian hB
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
        rowCont (calibratedSource_brownian hB) H r s ω :=
  calibrated_stopped_sde (calibratedSource_brownian hB) (zeroBrownian_continuous hB)
    H hν hα hχ hT hx

/-- The constructed reference's closed first-awareness event has the
evaluated RC7 cosine-series probability. Initial contact, zero physical
threshold and zero deadline use their actual event branches. -/
theorem calibrated_reference_probability (hB : IsBrownianReal B μ) (H : ℝ≥0)
    {ν χ α T x₀ : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α) :
    μ.real {ω | ∃ t ≤ H, α ≤ calibratedReference hB ν χ α T x₀ H t ω} =
      if α ≤ x₀ then 1 else if H = 0 then 0 else calibratedPassage ν χ T α x₀ H := by
  by_cases ha : α ≤ x₀
  · have he : x₀ = α := le_antisymm hx.2 ha
    subst x₀
    rw [ite_eq_left le_rfl]
    change μ.real {ω | ∃ t ≤ H,
      α ≤ calibratedStopped ν χ α T α H (zeroBrownian hB) (zeroBrownian_continuous hB) t ω} = 1
    rw [calibratedStopped_initial_hit hν hα hχ hT]
    simp
  · rw [ite_eq_right ha]
    by_cases hH : H = 0
    · subst H
      rw [ite_eq_left rfl]
      have he : {ω | ∃ t ≤ (0 : ℝ≥0),
          α ≤ calibratedReference hB ν χ α T x₀ 0 t ω} = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro ω hh
        exact ha ((calibratedStopped_zero_horizon hν hα hχ hT hx
          (zeroBrownian hB) (zeroBrownian_continuous hB) ω).1 hh)
      rw [he]
      simp
    · rw [ite_eq_right hH]
      exact calibrated_passage_series (calibratedSource_brownian hB)
        (zeroBrownian_continuous hB) (pos_iff_ne_zero.2 hH) hν
        (hx.1.trans_lt (lt_of_not_ge ha)) hχ hT hx

end
end MindFormal.A699Shared
