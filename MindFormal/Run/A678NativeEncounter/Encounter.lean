import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.GroupsWorld.FiniteComposition
import MindFormal.Tools.DurationIntegral
import MindFormal.Tools.A617Market.Information

set_option linter.style.header false

/-! Actual complete encounters. Pending deliveries and causal history have
arbitrary measurable types. Neither a finite history nor a restart law is
introduced. All kernels below disintegrate the supplied native continuation. -/
namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {Pending History Mark : Type*}
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]

/-- The declared actual instrument, with all entering information retained. -/
structure Instrument where
  pending : Ω → Pending
  history : Ω → History
  entry : Ω → ℝ≥0
  exit : Ω → WithTop ℝ≥0
  marks : Ω → Mark
  entryBefore : Bool
  deadlineClosed : Bool
  pending_measurable : Measurable pending
  history_measurable : Measurable history
  entry_measurable : Measurable entry
  exit_measurable : Measurable exit
  marks_measurable : Measurable marks

namespace Instrument
variable (D : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))

abbrev Entering := ((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) ×
  (((a : A) → Bool → ℝ≥0) × (((a : A) → Fin (N a) → ℝ≥0) × (Pending × History)))

abbrev record := E.observed.offerRecord D.entry D.exit D.marks D.entryBefore D.deadlineClosed
abbrev enter := entering E D.pending D.history
abbrev kernel := bind E D.pending D.history D.entry D.exit D.marks
  D.entryBefore D.deadlineClosed

omit [StandardBorelSpace Mark] [Nonempty Mark] in
theorem measurable_record : Measurable (D.record E) :=
  E.observed.measurable_offerRecord D.entry_measurable D.exit_measurable
    D.marks_measurable _ _

omit [StandardBorelSpace Mark] [Nonempty Mark] in
theorem measurable_enter : Measurable (D.enter E) :=
  entering_measurable E D.pending_measurable D.history_measurable

instance kernel_probability : IsMarkovKernel (D.kernel E) :=
  E.observed.offerKernel_probability _ _ _ _ _ _ _

/-- Reuse the installed binding with the actual instrument, without a
successful-law premise or an additional statistic of the history. -/
theorem binding (floor : FloorOnly E) :
    NativeBinding E D.pending D.history D.entry D.exit D.marks
      D.entryBefore D.deadlineClosed :=
  native_binding E D.pending D.history D.entry D.exit D.marks D.entryBefore D.deadlineClosed
    floor D.pending_measurable D.history_measurable D.entry_measurable
    D.exit_measurable D.marks_measurable

/-- The computed kernel's actual output law, not a chosen marked measure. -/
theorem marginal (floor : FloorOnly E) :
    D.kernel E ∘ₘ μ.map (D.enter E) = μ.map (D.record E) := by
  rw [← Measure.snd_compProd, (D.binding E floor).joint,
    Measure.snd_map_prodMk (D.measurable_enter E) (D.measurable_record E)]

/-- Free sampling of the complete marked record retains arbitrary dependence. -/
def freeLaw (π : Measure (Entering (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
    (Pending := Pending) (History := History)))
    (free : Set (OfferRecord A N n V Λ Mark)) : Measure (OfferRecord A N n V Λ Mark) :=
  cond (D.kernel E ∘ₘ π) free

end Instrument
end
end MindFormal.A678NativeEncounter
