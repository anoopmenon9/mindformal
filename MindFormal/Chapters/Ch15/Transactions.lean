import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace
import MindFormal.Run.EncounterKernel
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The marked next context contains the actual native timed output,
including deferral. The context may be the whole retained history. -/
def record {X : Type*} (E : StateExperiment Ω N n T Λ J)
    (next : Ω → X) (H : ℝ≥0) (k : ℕ) (ω : Ω) : X × ActionSlot (Fin N) :=
  (next ω, E.supportRecord H false k ω)

/-- TX1.1's native marked transition, ordinary activity-floor corner.
The complete entering and next-context instruments and their measurability
are named. This conditional distribution is proved without asserting a
restart/Markov property for a reduced physical state. -/
theorem marked_transition_own_floor_corner {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (E : StateExperiment Ω N n T Λ J)
    (enter next : Ω → X) (he : Measurable enter) (hn : Measurable next)
    (H : ℝ≥0) (k : ℕ) (f : X × ActionSlot (Fin N) → ℝ)
    (hf : StronglyMeasurable f) (hi : Integrable (fun ω ↦ f (record E next H k ω)) E.ground.μ) :
    letI : IsProbabilityMeasure E.ground.μ := E.ground.probability
    E.ground.μ[fun ω ↦ f (record E next H k ω) | MeasurableSpace.comap enter inferInstance]
      =ᵐ[E.ground.μ] fun ω ↦ ∫ r, f r ∂encounterKernel E.ground.μ enter
        (record E next H k) (enter ω) := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  exact encounter_conditional_read E.ground.μ enter (record E next H k) he
    (hn.prodMk (E.support_record_measurable H false k)) f hf hi

end
end MindFormal.Transactions
