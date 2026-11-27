import MindFormal.Tools.MinorizedObservables
import MindFormal.Tools.VaryingProbability
set_option linter.style.header false

namespace MindFormal.MinorizedInvariant
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology VaryingProbability
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]

/-- OM2.1's complete-state route: an invariant probability actually
approached from the specified entering law against every bounded measurable
read. This definition makes no assertion of existence. -/
def Reached (κ : Kernel X X) (μ π : Measure X) : Prop :=
  IsProbabilityMeasure π ∧ κ ∘ₘ π = π ∧
    ReadsTendsto (iterate κ μ) π atTop

/-- OM1's positive m-step minorization proves bounded-read convergence
from every entering probability to any invariant probability. -/
theorem readsTendsto_blocks (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (hpos : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ power κ m x)
    (π : Measure X) [IsProbabilityMeasure π] (hi : κ ∘ₘ π = π)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ReadsTendsto (iterate κ μ) π atTop := by
  intro f hf ⟨C, hC⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ iterate_integral_bound_blocks κ ν ε hε m minor π hi μ n hf hC)
  simpa using (rate_tendsto ε hε hpos hm).const_mul (2 * C)

/-- Under the entry's minorization, the reached set is precisely the
singleton invariant probability; existence and convergence are proved. -/
theorem reached_singleton_blocks (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (hpos : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ power κ m x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ π, Reached κ μ π ∧ ∀ ζ, Reached κ μ ζ ↔ ζ = π := by
  obtain ⟨π, hp, hi, _⟩ := exists_invariant_blocks κ ν ε hε m hpos minor
  let := hp
  have hr : Reached κ μ π :=
    ⟨hp, hi, readsTendsto_blocks κ ν ε hε hpos m hm minor π hi μ⟩
  refine ⟨π, hr, fun ζ ↦ ⟨fun hz ↦ ?_, fun he ↦ he ▸ hr⟩⟩
  let := hz.1
  exact invariant_unique_blocks κ ν ε hε m hpos minor ζ π hz.2.1 hi

end
end MindFormal.MinorizedInvariant
