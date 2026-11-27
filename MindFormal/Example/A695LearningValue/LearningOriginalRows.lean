import MindFormal.Example.A695LearningValue.LearningMixedBlankOU
import MindFormal.Tools.DeterministicBrownianShift.TubePrice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

/-- Every mixed-scale row is its diagonal loading of the original finite
source, simultaneously in time. This is not a replacement Brownian law. -/
theorem mixed_original_rows : ∀ᵐ z ∂B.μ, ∀ t ≤ H, ∀ j,
    ((mixedExperiment P D s hs B hB H).supportHistory z).driver t (noiseRow j)=
      s j*B.brownian j t z := by
  let E := mixedExperiment P D s hs B hB H
  filter_upwards [E.ownPath_constant (mixedNoise N P s),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with z he hg t ht j
  have htE : t ≤ E.horizon := by
    change t ≤ (⟨H,0,0,0⟩ : EpisodeCalendar).boundary 4
    simpa [EpisodeCalendar.boundary] using ht
  rw [E.own_driver_eq hg t (noiseRow j),he t htE (noiseRow j)]
  change loadedSum ((mixedNoise N P s).matrix (noiseRow j)) B.brownian t z=_
  rcases j with ij | (i | iba) <;>
    simp [loadedSum,mixedNoise,CoholdingExample.anisotropicMatrix,
      CoholdingExample.rationalLoading,noiseRow,apply_ite]

end
end MindFormal.A695LearningValue.LearningLeading
