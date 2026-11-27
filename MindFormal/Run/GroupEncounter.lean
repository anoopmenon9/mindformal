import MindFormal.Run.GroupRecords
set_option linter.style.header false

namespace MindFormal.GroupEncounter
noncomputable section
open MeasureTheory ProbabilityTheory
variable {Ω A X : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- The complete next-context instrument and all actual timed group acts.
Absence, duration, delivery and eligibility can remain in the context. -/
def record (D : Ω → PhysicalGroupData A H N n T Λ) (next : Ω → X)
    (k : ℕ) (ω : Ω) : X × ((a : A) → ActionSlot (Fin (N a))) :=
  (next ω, (D ω).record false k)

/-- The constructed finite group's full marked transition, conditional on
the declared entering information. This proves a conditional-distribution
identity; encounter-time restart and reduced-state Markovity are not assumed
or concluded. Ordinary activity floors and additive drivers; member sizes may differ. -/
theorem conditional_read_additive_floor_corner
    (D : Ω → PhysicalGroupData A H N n T Λ)
    (prescribedRecordMeasurable : ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c)))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (enter next : Ω → X)
    (he : Measurable enter) (hn : Measurable next) (k : ℕ)
    (f : X × ((a : A) → ActionSlot (Fin (N a))) → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (record D next k ω)) μ) :
    μ[fun ω ↦ f (record D next k ω) | MeasurableSpace.comap enter inferInstance]
      =ᵐ[μ] fun ω ↦ ∫ r, f r ∂encounterKernel μ enter (record D next k) (enter ω) :=
  encounter_conditional_read μ enter (record D next k) he
    (hn.prodMk (physical_group_record_measurable D prescribedRecordMeasurable false k)) f hf hi

end
end MindFormal.GroupEncounter
