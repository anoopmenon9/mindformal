import MindFormal.Run.SupportRecords
set_option linter.style.header false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Each stage tests an actual timed native output, including deferral.
Initialization can be included as stage zero of the declared experiment. -/
def stage (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (test : ℕ → Set (ActionSlot (Fin N))) (k : ℕ) : Set Ω :=
  E.supportRecord H false k ⁻¹' test k

/-- PG1.15 on the mind's own native outputs: exact finite-prefix error
is one minus the product of conditional successes, including zero-mass
prefixes. No independence or correction of earlier failed stages. This
does not supply the missing role/preparation acquisition construction. -/
theorem native_prefix_error_own_floor_corner (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (test : ℕ → Set (ActionSlot (Fin N)))
    (htest : ∀ k, MeasurableSet (test k)) (r : ℕ) :
    E.ground.μ.real (prefixEvent (stage E H test) r)ᶜ =
      1 - ∏ k ∈ Finset.range r, conditionalSuccess E.ground.μ (stage E H test) k := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  exact prefix_error E.ground.μ (stage E H test)
    (fun k ↦ (E.support_record_measurable H false k) (htest k)) r

end
end MindFormal.Page
