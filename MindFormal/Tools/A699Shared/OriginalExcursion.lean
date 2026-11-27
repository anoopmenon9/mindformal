import MindFormal.Tools.A699Shared.PredictableSections
import MindFormal.Tools.GroupsWorld.RowLinearity
import MindFormal.Tools.BoxNoise
import MindFormal.Tools.ContinuousExponentialMean
import MindFormal.Tools.LocalNoise
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The original-row exponential excursion price intersected with a
future enclosure event. Only the actual pathwise quadratic-energy bound
on that event is required. The bounded-bracket exponential inequality
supplies the price without conditioning, independence, or a new filtration.
This permits RC7's loading-error bill to be unioned with the enclosure bill. -/
theorem original_excursion_on_event (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) (r : OriginalRow ℱ μ H J)
    (G : Set Ω) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (hr : ∀ᵐ ω ∂μ, ω ∈ G → ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      ∑ j, (r j (t, ω)) ^ 2 ≤ σ ^ 2) :
    μ.real {ω | ω ∈ G ∧ ∃ t ≤ H, a ≤ |rowCont hB H r t ω|} ≤
      min 1 (2 * Real.exp (-a ^ 2 / (2 * (σ ^ 2 * H)))) := by
  have hHp : 0 < (H : ℝ) := hH
  have hV : 0 < σ ^ 2 * H := by positivity
  have hsub : {ω | ω ∈ G ∧ ∃ t ≤ H, a ≤ |rowCont hB H r t ω|} ≤ᵐ[μ]
      {ω | (∃ t ≤ H, a ≤ |itoVecCont B H r t ω|) ∧
        sqIntegral H (fun z j ↦ r j z) ω ≤ ENNReal.ofReal (σ ^ 2 * H)} := by
    filter_upwards [rowCont_finite hB H r, hr] with ω he hr hω
    obtain ⟨t, ht, ha⟩ := hω.2
    exact ⟨⟨t, ht, by rwa [← he t]⟩,
      sqIntegral_le_of_path (fun z j ↦ r j z) ω (hr hω.1)⟩
  have hb := (measure_mono_ae hsub).trans (itoVecCont_exp_bound_abs hB r le_rfl ha hV)
  apply le_min (by exact measureReal_le_one)
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 2 * Real.exp (-a ^ 2 / (2 * (σ ^ 2 * H))))] using hh

/-- Zero loading mismatch has zero original integral on the enclosure
event, simultaneously throughout the horizon. This covers RC7's δT=0
branch with exactly zero additional failure and excursion allowance. -/
theorem original_zero_on_event (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (r : OriginalRow ℱ μ H J) (G : Set Ω)
    (hr : ∀ᵐ ω ∂μ, ω ∈ G → ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      ∑ j, (r j (t, ω)) ^ 2 ≤ 0) :
    ∀ᵐ ω ∂μ, ω ∈ G → ∀ t ≤ H, rowCont hB H r t ω = 0 := by
  filter_upwards [rowCont_finite hB H r, itoVecCont_eq_zero_of_sqIntegral hB r, hr]
    with ω he hz hr hω t ht
  have hb := sqIntegral_le_of_path (σ := 0) (fun z j ↦ r j z) ω
    (by simpa using hr hω)
  have hzero : sqIntegral H (fun z j ↦ r j z) ω = 0 := by simpa using hb
  rw [he t]
  exact hz H le_rfl hzero t ht

end
end MindFormal.A699Shared
