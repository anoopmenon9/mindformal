import MindFormal.Chapters.Ch11.A617PaperConsumers.Obstructions

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open Set MeasureTheory
open A617PaperConsumers
open scoped NNReal

variable {Ω Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace U]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- 25.12.5. P: a common native experiment with its entire continuous state,
both timed native records, and any measurable accessible paper/input/private
record. H: exclusive requested answers; an unreceived interpretation is not
added to this record. C: its two errors sum to at least one. The conditional
interactive-channel result derives equality at every finite accessible
depth, and the general distinct-law bound is 1-TV. Adaptive focus, II/III
learning, returned paper and randomized common decoders are included. This
is an obstruction, not a claim that the optimum abstract test is native. -/
@[clause "25.12" 5]
theorem result_25_12_5_L635 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (extra : Ω → Y) (he : Measurable extra)
    (A B : Set (FullRecord N n T Λ H Y))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    (1 ≤ (nativeRecordLaw E H extra).real Aᶜ + (nativeRecordLaw E H extra).real Bᶜ) ∧
    InteractiveObstruction (FullRecord N n T Λ H Y) U ∧
    (∀ (μ ν : Measure Y), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      ∀ (C D : Set Y), MeasurableSet C → MeasurableSet D → Disjoint C D →
        1 - Page.totalVariation μ ν ≤ μ.real Cᶜ + ν.real Dᶜ) := by
  refine ⟨native_record_obstruction E H extra he A B hA hB hAB,
    interactive_obstruction, ?_⟩
  intro μ ν hμ hν C D hC hD hCD
  let := hμ
  let := hν
  exact exclusive_errors μ ν hC hD hCD

/-- 25.12.6. P: any original full native run, with any paper-mediated
returned input. H: a content is absent from the output repertoire. C: it
cannot occur as an actual V act at any index or time. This follows from
native qualification, independently of the amount of paper or learned W;
paper cannot add a new D13 motor command. -/
@[clause "25.12" 6]
theorem result_25_12_6_L635 (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (hi : G.reads.outputs i = false) :
    ∀ (H t : ℝ) (k : ℕ), ((G.native H false).search k).event ≠ some (t, i) := by
  intro H t k h
  have hm := (native_output_member G H t k i h).1
  rw [hi] at hm
  exact Bool.noConfusion hm

omit [Fintype T] [Fintype Λ] in
/-- 25.13.5. P: opposite negative-sign or role interpretations with the
same complete accessible teaching/interaction channels and common native
algorithm. H: exclusive answers. C: the two-error floor at every finite
interactive depth, on a record space containing all state, both native
records and paper. All learned and computed operations are retained in the
common instrument. Thus an interpreted search supplies new received
evidence only when it actually changes these channels; absent negative
teaching or an unobserved role supplies no distinction. No conversion of
25.2's separate acquired bank into a local parser is claimed. -/
@[clause "25.13" 5]
theorem result_25_13_5_L635 (H : ℝ≥0) :
    InteractiveObstruction (FullRecord N n T Λ H Y) U :=
  interactive_obstruction

end
end MindFormal.A630PaperPrograms
