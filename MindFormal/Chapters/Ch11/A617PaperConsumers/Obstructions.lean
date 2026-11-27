import MindFormal.Tools.A617PaperConsumers.ExclusiveErrors
import MindFormal.Chapters.Ch11.A617PaperConsumers.Information
import MindFormal.Chapters.Ch11.A617PaperConsumers.Routes

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Page
open scoped NNReal

variable {Ω Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace U]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- Full native augmented history law under a semantic reinterpretation.
An unreceived meaning annotation is deliberately absent from this record. -/
def nativeRecordLaw (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (extra : Ω → Y) : Measure (FullRecord N n T Λ H Y) :=
  E.ground.μ.map (fullRecord E H extra)

theorem native_record_obstruction (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (extra : Ω → Y) (he : Measurable extra)
    (A B : Set (FullRecord N n T Λ H Y))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    1 ≤ (nativeRecordLaw E H extra).real Aᶜ + (nativeRecordLaw E H extra).real Bᶜ := by
  let := E.ground.probability
  have : IsProbabilityMeasure (nativeRecordLaw E H extra) :=
    (Measure.isProbabilityMeasure_map_iff (full_record_measurable E H extra he).aemeasurable).mpr
      (by infer_instance)
  exact common_law_obstruction _ hA hB hAB

/-- 25.2.1. P: exclusive represented negative/alternative responses on the
complete available record, with all native acquisition, retention, command,
refusal and return failures included in their complements. H: both errors
are at most epsilon. C: the necessary demonstrated TV distinction; the
native response must also be an existing output and qualify at its actual
act. This is a necessary criterion and does not identify an abstract density
test with a freely acquired native negative operation. -/
@[clause "25.2" 1]
theorem result_25_2_1_L622 (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (ε : ℝ) (ha : μ.real Aᶜ ≤ ε) (hb : ν.real Bᶜ ≤ ε) :
    1 - 2 * ε ≤ totalVariation μ ν ∧
    (∀ (G : PhysicalGlobalData N n T Λ) H t k i,
      ((G.native H false).search k).event = some (t, i) → G.reads.outputs i = true ∧
        G.reads.actionBar ≤ G.reads.output (physicalReadState i (G.realPath t))) :=
  ⟨exclusive_information μ ν hA hB hAB ha hb, native_output_member⟩

/-- 25.2.2. P: two missing negative interpretations of the same complete
received-stream experiment, with exclusive requested responses. H: no
interpretation is added to the available record; common dynamics, initial
information, innovations and all action-contingent returns are retained.
C: their errors sum to at least one, for every measurable read of the entire
native path and both records. The general conditional-channel induction is
also included on this full record space, so identical final laws are derived
from the received channels at every accessible history. Deleting a positive presentation alone
    cannot
choose either negative response. Noise may still produce a negative act. -/
@[clause "25.2" 2]
theorem result_25_2_2_L622 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (extra : Ω → Y) (he : Measurable extra)
    (A B : Set (FullRecord N n T Λ H Y))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    (1 ≤ (nativeRecordLaw E H extra).real Aᶜ + (nativeRecordLaw E H extra).real Bᶜ) ∧
    InteractiveObstruction (FullRecord N n T Λ H Y) U :=
  ⟨native_record_obstruction E H extra he A B hA hB hAB, interactive_obstruction⟩

/-- 25.2.9. P: any finite demonstration count and a requested tolerance
below one half. H: CO1.2's conditional revealing statistics, whose positive
rate is not bounded below by the acquisition conditions. C: a strictly
positive revealing rate with exact informational error still too large.
Thus even the abstract evidence test has no universal demonstration count;
the native route has additional acquisition, race and return obligations. -/
@[clause "25.2" 9]
theorem result_25_2_9_L622 (m : ℕ) (ε : ℝ) (he0 : 0 < ε) (he1 : ε < 1 / 2) :
    ∃ π : ℝ, 0 < π ∧ π < 1 ∧ ε < (1 / 2 : ℝ) * (1 - π) ^ m :=
  no_uniform_evidence_count m he0 he1

/-- 25.2.13. P: a forward positive-consequence experiment; reinterpret the
otherwise missing negative literals while preserving the entire received
experiment and every action-conditioned continuation. H: exclusive negative
answers. C: the complete-record two-error floor, regardless of training,
moving reward/cost values, focus, acts or how well the forward answer works.
This does not assert that a noisy trajectory never emits a negative. -/
@[clause "25.2" 13]
theorem result_25_2_13_L622 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (extra : Ω → Y) (he : Measurable extra)
    (A B : Set (FullRecord N n T Λ H Y))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    (1 ≤ (nativeRecordLaw E H extra).real Aᶜ + (nativeRecordLaw E H extra).real Bᶜ) ∧
    InteractiveObstruction (FullRecord N n T Λ H Y) U :=
  ⟨native_record_obstruction E H extra he A B hA hB hAB, interactive_obstruction⟩

/-- 25.2.14. P: the same positive forward demonstrations with the otherwise
missing negative interpretation or modus-tollens address route swapped.
H: identical complete available experiment and exclusive requested backward
answers, including refusal/return failures as errors. C: their error sum is
at least one. Positive forward access therefore supplies no missing reliable
MT operation; teaching a distinct route changes these premises. -/
@[clause "25.2" 14]
theorem result_25_2_14_L622 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (extra : Ω → Y) (he : Measurable extra)
    (A B : Set (FullRecord N n T Λ H Y))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    (1 ≤ (nativeRecordLaw E H extra).real Aᶜ + (nativeRecordLaw E H extra).real Bᶜ) ∧
    InteractiveObstruction (FullRecord N n T Λ H Y) U :=
  ⟨native_record_obstruction E H extra he A B hA hB hAB, interactive_obstruction⟩

/-- 25.2.19. P: represented marks and exclusive requested answers on their
complete available record. H: a common native response instrument with both
errors at most epsilon. C: its exact necessary information condition and
the independent existing-output/qualification obligation of a native act.
Abstract information sufficiency is not acquired response sufficiency. -/
@[clause "25.2" 19]
theorem result_25_2_19_L622 (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (ε : ℝ) (ha : μ.real Aᶜ ≤ ε) (hb : ν.real Bᶜ ≤ ε) :
    1 - 2 * ε ≤ totalVariation μ ν ∧
    (∀ (G : PhysicalGlobalData N n T Λ) H t k i,
      ((G.native H false).search k).event = some (t, i) → G.reads.outputs i = true ∧
        G.reads.actionBar ≤ G.reads.output (physicalReadState i (G.realPath t))) :=
  result_25_2_1_L622 μ ν A B hA hB hAB ε ha hb

/-- 25.2.20. P: the filler-bearing return laws conditional on any fixed
other available history, and exclusive correct current-filler returns.
H: probability laws on that conditional record. C: the exact TV return-error
floor; equality of filler-bearing laws gives the half-error obstruction,
even with different irrelevant reward pulses. Sufficiently accurate returns
require TV >= 1-2 epsilon. In addition a literal returned as a V act must be
an existing output and qualify on the actual full history. Distinct returns
remove equality only; the part-5 copy margins remain a separate requirement. -/
@[clause "25.2" 20]
theorem result_25_2_20_L622 (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    (1 - totalVariation μ ν ≤ μ.real Aᶜ + ν.real Bᶜ) ∧
    (μ = ν → 1 ≤ μ.real Aᶜ + ν.real Bᶜ) ∧
    (∀ ε, μ.real Aᶜ ≤ ε → ν.real Bᶜ ≤ ε → 1 - 2 * ε ≤ totalVariation μ ν) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) H t k i,
      ((G.native H false).search k).event = some (t, i) → G.reads.outputs i = true ∧
        G.reads.actionBar ≤ G.reads.output (physicalReadState i (G.realPath t))) := by
  refine ⟨exclusive_errors μ ν hA hB hAB, ?_, ?_, native_output_member⟩
  · intro h; subst ν; exact common_law_obstruction μ hA hB hAB
  · intro ε ha hb; exact exclusive_information μ ν hA hB hAB ha hb

/-- 25.2.22. P: opposite unreceived negative meanings of a positive-only
or omitted-positive teaching record. H: the same full received experiment,
with every responsive input and innovation included and exclusive correct
negative answers. C: the complete-record error floor. Nonpresentation may
be informative after an informative coverage/completion check, but no such
check is manufactured from its absence in this experiment. -/
@[clause "25.2" 22]
theorem result_25_2_22_L622 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (extra : Ω → Y) (he : Measurable extra)
    (A B : Set (FullRecord N n T Λ H Y))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    (1 ≤ (nativeRecordLaw E H extra).real Aᶜ + (nativeRecordLaw E H extra).real Bᶜ) ∧
    InteractiveObstruction (FullRecord N n T Λ H Y) U :=
  ⟨native_record_obstruction E H extra he A B hA hB hAB, interactive_obstruction⟩

end
end MindFormal.A617PaperConsumers
