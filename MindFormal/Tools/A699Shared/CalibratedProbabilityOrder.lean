import MindFormal.Tools.A699Shared.CalibratedEndpoints
import MindFormal.Tools.A699Shared.ReflectedLevelOrder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory BrownianAbsorption
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

theorem calibrated_zero_start_reflected (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H)
    {ν χ α T : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) :
    calibratedPassage ν χ T α 0 H =
      μ.real (reflectedHit (B ()) hc H (calibratedLength ν χ T α)) := by
  rw [reflectedHit_probability_series hB hc hH (calibrated_length_pos hν hα hχ hT)]
  simp only [calibratedPassage, calibrated_transform_zero, mul_zero, mixedCosineSeries_zero]

/-- At fixed calibration and positive threshold/deadline, the complete
constant target strictly increases the zero-start awareness probability.
The proof orders transformed lengths and constructs a positive separating
Brownian tube; it never orders alternating series term by term. -/
theorem calibrated_passage_target_strictMono (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H)
    {ν χ α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) :
    StrictMonoOn (fun T ↦ calibratedPassage ν χ T α 0 H) (Ici 0) := by
  intro T hT S hS hTS
  change calibratedPassage ν χ T α 0 H < calibratedPassage ν χ S α 0 H
  rw [calibrated_zero_start_reflected hB hc hH hν hα hχ hT,
    calibrated_zero_start_reflected hB hc hH hν hα hχ hS]
  exact reflectedHit_probability_strictAnti hB hc hH
    (calibrated_length_pos hν hα hχ hS).le (calibrated_length_pos hν hα hχ hT).le
    (calibrated_length_strictAnti hν hα hχ hT hS hTS)

/-- The zero-target probability is a strictly positive floor uniform over
every nonnegative complete target. Its length is the evaluated inverse-sine
zero-target length, proved in `calibrated_zero_target_length`. This is the
same calibration for every history and retains χ > sqrt(2ν) α. -/
theorem calibrated_passage_uniform_floor (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H)
    {ν χ α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) :
    0 < calibratedPassage ν χ 0 α 0 H ∧
      ∀ T, 0 ≤ T → calibratedPassage ν χ 0 α 0 H ≤ calibratedPassage ν χ T α 0 H := by
  constructor
  · rw [calibrated_zero_start_reflected hB hc hH hν hα hχ le_rfl]
    exact reflectedHit_probability_pos hB hc hH (calibrated_length_pos hν hα hχ le_rfl).le
  · intro T hT
    exact (calibrated_passage_target_strictMono hB hc hH hν hα hχ).monotoneOn
      (show (0 : ℝ) ∈ Ici 0 from by simp) hT hT

theorem calibrated_passage_lt_one (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H)
    {ν χ α T : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) :
    calibratedPassage ν χ T α 0 H < 1 := by
  rw [calibrated_zero_start_reflected hB hc hH hν hα hχ hT]
  have hzero : reflectedHit (B ()) hc H 0 = univ := by
    apply eq_univ_of_forall
    intro ω
    exact ⟨0, bot_le, (reflectedBrownianPath_zero (le_refl 0) _ (hc ω)).ge⟩
  have hl := calibrated_length_pos hν hα hχ hT
  have h := reflectedHit_probability_strictAnti hB hc hH (show (0 : ℝ) ∈ Ici 0 from by simp)
    hl.le hl
  simpa [hzero] using h

end
end MindFormal.A699Shared
