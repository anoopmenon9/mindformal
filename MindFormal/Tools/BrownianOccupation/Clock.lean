import MindFormal.Tools.BrownianOccupation.Oscillation
import MindFormal.Tools.BrownianOccupation.Sublinear
import MindFormal.Tools.BrownianOccupation.Transfer
set_option linter.style.header false

/-! The Brownian sign clock's two physical-time rates. Identification
with a source mind's action guard and V records is a separate application
obligation; this module concerns the existing mathematical native recursion.
-/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- The occupation oscillation, whole-half-line null zero set and
sublinear preceding-zero error hold together on one Brownian realization.
Every horizon in the two limits is real physical time. -/
theorem ae_occupation_and_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∀ᵐ ω ∂μ, Continuous (fun t ↦ B t ω) ∧ B 0 ω = 0 ∧
      volume (Ici 0 ∩ {t : ℝ | B t.toNNReal ω = 0}) = 0 ∧
      Tendsto (fun H : ℝ ↦ zeroTime (fun t ↦ B t.toNNReal ω) θ H / H) atTop (𝓝 0) ∧
      liminf (fun H : ℝ ↦ positiveTime (fun t ↦ B t.toNNReal ω) H / H) atTop = 0 ∧
      limsup (fun H : ℝ ↦ positiveTime (fun t ↦ B t.toNNReal ω) H / H) atTop = 1 := by
  filter_upwards [ae_path_properties hB, ae_zeroTime_sublinear hB hθ,
    ae_occupation_limits hB] with ω hp hz ho
  exact ⟨hp.1, hp.2.1, hp.2.2, hz, ho.1, ho.2⟩

/-- The first-nonnegative-after-pause native sign clock has lower rate
zero and upper rate `1/θ`, almost surely at all real horizons. It counts
the initial event and endpoint events. No statement about a constructed
learning mind is made without its source guard/clock identification. -/
theorem ae_sign_clock_rates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∀ᵐ ω ∂μ,
      liminf (fun H : ℝ ↦ (RefractoryOccupation.count (fun t ↦ B t ω) θ H.toNNReal : ℝ) / H)
        atTop = 0 ∧
      limsup (fun H : ℝ ↦ (RefractoryOccupation.count (fun t ↦ B t ω) θ H.toNNReal : ℝ) / H)
        atTop = 1 / (θ : ℝ) := by
  filter_upwards [ae_occupation_and_error hB hθ] with ω hω
  exact RefractoryOccupation.rate_limits_of_occupation hω.1 (hω.2.1.symm ▸ le_rfl) hθ
    hω.2.2.2.1 hω.2.2.2.2.1 hω.2.2.2.2.2

end
end MindFormal.BrownianOccupation
