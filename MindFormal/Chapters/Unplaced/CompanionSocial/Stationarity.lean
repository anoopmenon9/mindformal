import MindTag
import MindFormal.Tools.CompanionSocial.Stationarity
import MindFormal.Tools.CompanionSocial.Contraction

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- 19.6.1: minorization of the ACTUAL homogeneous complete-state kernel
contracts normalized bounded-test TV by (1−ε) times the initial distance,
for every pair of entering probability laws, including ε=1. -/
@[clause "19.6" 1]
theorem result_19_6_1 (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positive : ε ≠ 0) (minor : ∀ x, ε • ν ≤ κ x)
    (μ ζ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ζ] :
    CompanionObservation.recordTV (κ ∘ₘ μ) (κ ∘ₘ ζ) ≤
      (1 - ε).toReal * CompanionObservation.recordTV μ ζ := by
  by_cases hz : ε = 0
  · exact (positive hz).elim
  · exact minorized_contraction κ ν ε hε minor μ ζ

/-- 19.6.2: `X` is the specified homogeneous sufficient COMPLETE state,
including every live mind, clock, history and world coordinate. The
displayed minorization is on its actual kernel. The invariant probability
is constructed, rather than postulated. -/
@[clause "19.6" 2]
theorem result_19_6_2 (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positive : ε ≠ 0) (minor : ∀ x, ε • ν ≤ κ x) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧ κ ∘ₘ π = π ∧
      ∀ ζ : Measure X, IsProbabilityMeasure ζ → κ ∘ₘ ζ = ζ → ζ = π := by
  obtain ⟨π, hp, hi, hu, _⟩ := minorized_unique_and_rate κ ν ε hε positive minor
  exact ⟨π, hp, hi, hu⟩

/-- 19.6.3: full-state probability laws converge to the constructed unique
invariant in event-normalized total variation, uniformly over every
initial probability, with geometric factor 1−ε (also at ε=1). -/
@[clause "19.6" 3]
theorem result_19_6_3 (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positive : ε ≠ 0) (minor : ∀ x, ε • ν ≤ κ x) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧ κ ∘ₘ π = π ∧
      (∀ ζ : Measure X, IsProbabilityMeasure ζ → κ ∘ₘ ζ = ζ → ζ = π) ∧
      ∀ μ : Measure X, ∀ [IsProbabilityMeasure μ],
        (∀ n, setTV (MinorizedInvariant.iterate κ μ n) π ≤ (1 - ε).toReal ^ n) ∧
        Tendsto (fun n ↦ setTV (MinorizedInvariant.iterate κ μ n) π) atTop (𝓝 0) :=
  minorized_unique_and_rate κ ν ε hε positive minor

end
end MindFormal.CompanionSocial
