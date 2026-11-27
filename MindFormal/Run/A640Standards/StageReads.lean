import MindFormal.Run.A640Standards.NativeRows
import MindFormal.Run.NativeProcesses
import MindFormal.Run.FiniteStageLaw
import MindFormal.Run.StageNoAct

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards.NativeRows
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

abbrev NativeMark (A : Type*) (N : A → ℕ) (D : Type*) :=
  Bool × ((a : A) → Option (Fin (N a))) × (A → D)

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {D C : Type*} [MeasurableSpace D]

/-- Read the actual timed V slot of the completed encounter. The declared
free flag and full feedback are read from that same complete record. -/
def recordMark (round : ℕ) (index : A → ℕ)
    (free : OfferRecord A N n V Λ Unit → Bool)
    (feedback : OfferRecord A N n V Λ Unit → A → D)
    (y : OfferRecord A N n V Λ Unit) : NativeMark A N D :=
  (free y, (fun a ↦ (y.2.2.1 round a false (index a)).2.elim some (fun _ ↦ none)),
    feedback y)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem recordMark_measurable (round : ℕ) (index : A → ℕ)
    (free : OfferRecord A N n V Λ Unit → Bool)
    (feedback : OfferRecord A N n V Λ Unit → A → D)
    (hf : Measurable free) (hd : Measurable feedback) :
    Measurable (recordMark round index free feedback) := by
  apply hf.prodMk
  apply Measurable.prodMk _ hd
  apply Measurable.of_eval
  intro a
  apply (measurable_of_countable (fun z : Fin (N a) ⊕ Unit ↦
    z.elim some (fun _ ↦ none))).comp
  have hs : Measurable fun y : OfferRecord A N n V Λ Unit ↦
      (y.2.2.1 round a false (index a)).2 := by fun_prop
  exact hs

/-- Off-menu native labels and absent acts remain None. The raw finite
parent mark still distinguishes these two causes of invalid play. -/
def instrument (decode : (a : A) → Fin (N a) → Option C) (nullRecord : D) :
    StageInstrument (NativeMark A N D) A (Option C) D where
  free := Prod.fst
  act := fun r a ↦ (r.2.1 a).bind (decode a)
  record := fun r ↦ r.2.2
  nullRecord := nullRecord

/-- The retained-state kernel is computed as a marginal of the complete
native record. Sufficiency of the declared retained variable is the printed
protocol hold; it is never inferred from supports alone. -/
def retainedKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (retain : Y → X) : Kernel X X := κ.map retain

theorem retainedKernel_markov {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (retain : Y → X) (hr : Measurable retain) :
    IsMarkovKernel (retainedKernel κ retain) := Kernel.IsMarkovKernel.map κ hr

end
end MindFormal.A640Standards.NativeRows
