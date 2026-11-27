import MindFormal.Run.A630GameLearning.Nodes
import MindFormal.Run.A678NativeEncounter.Occupation
import MindFormal.Tools.A630GameLearning.Sampling
import MindFormal.Tools.A630GameLearning.SequenceResponse

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise Set
open scoped NNReal

variable {Ω A J Pending History : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Pending] [MeasurableSpace History] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (D : Interface Ω Pending History)

instance codeMeasurableSpace : MeasurableSpace (OfferCode A N n V Λ Unit) := inferInstance

instance finiteCodeMeasurableSpace (d : ℕ) : MeasurableSpace (Fin d → OfferCode A N n V Λ Unit) :=
  @MeasurableSpace.pi (Fin d) (fun _ ↦ OfferCode A N n V Λ Unit) (fun _ ↦ inferInstance)

/-- Standard Borel finite code of all edge records. Raw received input is
decoded without changing the entering conditioning information. No success
filter is used: infinite exits, other/early/invalid acts and missing acts
remain in these complete native codes and in the enclosing native record. -/
def instrument : A678NativeEncounter.Instrument (Ω := Ω) (Pending := Pending)
    (History := History) (Mark := Fin D.depth → OfferCode A N n V Λ Unit) where
  pending := D.pending
  history := D.history
  entry := D.entry 0
  exit := D.exit D.depth
  marks := fun ω i ↦ code E D i ω
  entryBefore := D.entryBefore 0
  deadlineClosed := D.deadlineClosed D.depth
  pending_measurable := D.pending_measurable
  history_measurable := D.history_measurable
  entry_measurable := D.entry_measurable 0
  exit_measurable := D.exit_measurable D.depth
  marks_measurable := Measurable.of_eval fun i ↦ code_measurable E D i

/-- The computed sequence kernel is an actual marked encounter instrument,
with each native edge bound to the SAME continuously learning experiment. -/
theorem marked_actual (floor : FloorOnly E) :
    (instrument E D).kernel E ∘ₘ μ.map ((instrument E D).enter E) =
      μ.map ((instrument E D).record E) ∧
    ∀ k, NativeBinding E D.pending D.history (D.entry k) (D.exit k) (fun _ ↦ ())
      (D.entryBefore k) (D.deadlineClosed k) :=
  ⟨(instrument E D).marginal E floor, edge_binding E D floor⟩

/-- Ergodic frequencies on the actual whole marked experiment. The event
read includes all native edge codes; the denominator counts free encounters. -/
theorem marked_empirical {next : Ω → Ω} (hnext : Ergodic next μ)
    (free event : Set (OfferRecord A N n V Λ (Fin D.depth → OfferCode A N n V Λ Unit)))
    (hf : MeasurableSet free) (he : MeasurableSet event)
    (pos : 0 < μ.real ((instrument E D).record E ⁻¹' free)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦
      birkhoffAverage ℝ next
        ((((instrument E D).record E ⁻¹' free) ∩
          ((instrument E D).record E ⁻¹' event)).indicator (fun _ ↦ (1 : ℝ))) n ω /
      birkhoffAverage ℝ next
        (((instrument E D).record E ⁻¹' free).indicator (fun _ ↦ (1 : ℝ))) n ω)
      Filter.atTop (nhds
        (μ.real ((instrument E D).record E ⁻¹' (free ∩ event)) /
          μ.real ((instrument E D).record E ⁻¹' free))) :=
  empirical hnext _ _ ((instrument E D).measurable_record E hf)
    ((instrument E D).measurable_record E he) pos

end
end MindFormal.A630GameLearning.Sequential
