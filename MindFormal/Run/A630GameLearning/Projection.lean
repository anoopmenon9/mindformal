import MindFormal.Run.A630GameLearning.Marked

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

/-- Remove only the intermediate-label code; every native path, receipt,
duration, clock event and possible no-act record remains. -/
def strip {M : Type*} (r : OfferRecord A N n V Λ M) : OfferRecord A N n V Λ Unit :=
  (r.1, (r.2.1, (r.2.2.1, ())))

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem strip_measurable {M : Type*} [MeasurableSpace M] :
    Measurable (strip (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (M := M)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (measurable_snd.snd.fst.prodMk measurable_const))

def simultaneous : A678NativeEncounter.Instrument (Ω := Ω) (Pending := Pending)
    (History := History) (Mark := Unit) where
  pending := D.pending
  history := D.history
  entry := D.entry 0
  exit := D.exit D.depth
  marks := fun _ ↦ ()
  entryBefore := D.entryBefore 0
  deadlineClosed := D.deadlineClosed D.depth
  pending_measurable := D.pending_measurable
  history_measurable := D.history_measurable
  entry_measurable := D.entry_measurable 0
  exit_measurable := D.exit_measurable D.depth
  marks_measurable := measurable_const

/-- Integrating out intermediate labels gives precisely the native
one-encounter free instrument. This stronger record identity needs no
independence; on the declared one-move/no-early-information interface its
joint action read is exactly the simultaneous joint free-act law. -/
theorem simultaneous_projection (floor : FloorOnly E)
    (free : Set (OfferRecord A N n V Λ Unit)) (hf : MeasurableSet free) :
    ((instrument E D).freeLaw E (μ.map ((instrument E D).enter E)) (strip ⁻¹' free)).map strip =
      (simultaneous D).freeLaw E (μ.map ((simultaneous D).enter E)) free := by
  rw [A678NativeEncounter.Instrument.freeLaw, (instrument E D).marginal E floor,
    conditional_projection _ _ strip_measurable free hf,
    Measure.map_map strip_measurable ((instrument E D).measurable_record E),
    A678NativeEncounter.Instrument.freeLaw, (simultaneous D).marginal E floor]
  rfl

end
end MindFormal.A630GameLearning.Sequential
