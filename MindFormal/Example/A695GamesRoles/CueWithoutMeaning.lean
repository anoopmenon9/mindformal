import MindFormal.Example.A630TwoRaces.World

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces
open scoped NNReal

/-- The declared cue is port 0; the represented meaning has ports 1 and 2.
They are available distinct contents in a full native instance, not missing
indices. The entering state asserts no acquired semantic interpretation. -/
def cueMeaningStart : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inl i) => if i = 0 then 1 else 0
    | _ => 0,
    ⟨fun i ↦ by dsimp [mindActivity]; split_ifs <;> norm_num,
      fun i l ↦ by norm_num [mindTrace]⟩⟩

def cueMeaningPrepared : Prepared (raceMind (1/100000000) 1 10) :=
  { racePrepared (by norm_num : (0:ℝ) < 1/100000000) (by norm_num : (0:ℝ) < 1)
      10 false with start := cueMeaningStart }

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : RaceCoord → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hnull in
/-- An actual admitted complete continuation, with the ordinary physical
floor, strictly positive original activity/W/value noise, two unequal
positive value rates, nonconstant gain, value-dependent drive, native
attention pulses and both native schedules. Awareness of the declared cue
and absence of every represented meaning carrier follow from its primitive
entering state. No favorable read outcome is supplied. -/
theorem cue_without_meaning_witness :
    ∃ E : CompleteExperiment (A := Unit) (N := fun _ ↦ 3) (n := fun _ ↦ 2)
        (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB,
      CountableContinuationRepair.OrdinaryFloor E () ∧
      (∀ᵐ ω ∂μ,
        (E.observed.member ()).reads.awarenessBar ≤
          mindActivity (E.observed.path () 0 ω) 0 ∧
        ∀ i ∈ ({1,2} : Finset (Fin 3)),
          mindActivity (E.observed.path () 0 ω) i <
            (E.observed.member ()).reads.awarenessBar) := by
  refine ⟨cueMeaningPrepared.experiment hB hnull, cueMeaningPrepared.floor hB hnull, ?_⟩
  filter_upwards [cueMeaningPrepared.initial hB hnull] with ω hω
  rw [hω]
  have hm : (cueMeaningPrepared.experiment hB hnull).observed.member () =
      raceMind (1/100000000) 1 10 := rfl
  rw [hm]
  constructor
  · norm_num [raceMind, raceData, RationalMind.toInstance, cueMeaningStart,
      cueMeaningPrepared, mindActivity, A595Carried.Source.withGain, withRaceDrive]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;>
      norm_num [raceMind, raceData, RationalMind.toInstance, cueMeaningStart,
        cueMeaningPrepared, mindActivity, A595Carried.Source.withGain, withRaceDrive]

end
end MindFormal.A695GamesRoles
