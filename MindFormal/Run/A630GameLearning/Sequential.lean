import MindFormal.Run.A678NativeEncounter.Encounter
import MindFormal.Run.A640Standards.NativeRows
import Mathlib.Probability.ConditionalProbability

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal

variable {Ω A J Pending History : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Pending] [MeasurableSpace History] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The declared finite interface supplies observation cuts, not laws or
successful moves. Every native V/IV record, invalid/early act, missing mark
and infinite waiting time remains in the output. Tree labels, disclosures
and information sets are measurable reads of this complete record. `History`
includes the declared causal stream's unrestricted predictive information. -/
structure Interface (Ω Pending History : Type*) [MeasurableSpace Ω]
    [MeasurableSpace Pending] [MeasurableSpace History] where
  depth : ℕ
  pending : Ω → Pending
  history : Ω → History
  pending_measurable : Measurable pending
  history_measurable : Measurable history
  entry : ℕ → Ω → ℝ≥0
  exit : ℕ → Ω → WithTop ℝ≥0
  entry_measurable : ∀ k, Measurable (entry k)
  exit_measurable : ∀ k, Measurable (exit k)
  entryBefore : ℕ → Bool
  deadlineClosed : ℕ → Bool

abbrev Chunk := (ℝ≥0 × WithTop ℝ≥0) × OfferRecord A N n V Λ Unit

instance chunkMeasurableSpace : MeasurableSpace
    (Chunk (A := A) (N := N) (n := n) (V := V) (Λ := Λ)) :=
  @Prod.instMeasurableSpace _ _ inferInstance inferInstance

instance slotMeasurableSpace : MeasurableSpace
    (Unit ⊕ Chunk (A := A) (N := N) (n := n) (V := V) (Λ := Λ)) :=
  @Sum.instMeasurableSpace _ _ inferInstance inferInstance

abbrev Buffer := ℕ → Unit ⊕ Chunk (A := A) (N := N) (n := n) (V := V) (Λ := Λ)

instance bufferMeasurableSpace : MeasurableSpace
    (Buffer (A := A) (N := N) (n := n) (V := V) (Λ := Λ)) :=
  @MeasurableSpace.pi ℕ (fun _ ↦ Unit ⊕ Chunk (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ)) (fun _ ↦ inferInstance)

abbrev State := A678NativeEncounter.Instrument.Entering (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) (Pending := Pending) (History := History) ×
    Buffer (A := A) (N := N) (n := n) (V := V) (Λ := Λ)

/-- Build the history product explicitly: its decoded raw input coordinate
need not be standard Borel. The measurable space is the ordinary product. -/
instance stateMeasurableSpace : MeasurableSpace
    (State (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (Pending := Pending) (History := History)) :=
  @Prod.instMeasurableSpace _ _ inferInstance
    (@MeasurableSpace.pi ℕ (fun _ ↦ Unit ⊕ Chunk (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ)) (fun _ ↦ inferInstance))

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (D : Interface Ω Pending History)

def code (k : ℕ) := E.observed.offerCode
  (Classical.choice E.observed.exists_inputCoding) (D.entry k) (D.exit k) (fun _ ↦ ())

def decode (k : ℕ) (q : OfferCode A N n V Λ Unit) :
    Chunk (A := A) (N := N) (n := n) (V := V) (Λ := Λ) :=
  (q.2.2.1, decodeOffer (Classical.choice E.observed.exists_inputCoding).decode
    (D.entryBefore k) (D.deadlineClosed k) q)

theorem code_measurable (k : ℕ) : Measurable (code E D k) :=
  E.observed.measurable_offerCode _ (D.entry_measurable k) (D.exit_measurable k) measurable_const

theorem decode_measurable (k : ℕ) : Measurable (decode E D k) :=
  measurable_snd.snd.fst.prodMk
    (measurable_decodeOffer (Classical.choice E.observed.exists_inputCoding).measurable_decode _ _)

/-- A cumulative history retains its entire predecessor, including the
full initial physical state/clocks/pulses/pending/history, and all earlier
native chunks. No fixed-memory or physical-state Markov reduction occurs. -/
def insert (k : ℕ) (p : State (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
    (Pending := Pending) (History := History) ×
      Chunk (A := A) (N := N) (n := n) (V := V) (Λ := Λ)) :=
  (p.1.1, fun j ↦ if j = k then Sum.inr p.2 else p.1.2 j)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem insert_measurable (k : ℕ) : Measurable (insert (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (Pending := Pending) (History := History) k) := by
  apply Measurable.prodMk measurable_fst.fst
  apply Measurable.of_eval
  intro j
  by_cases h : j = k
  · simpa only [insert, h, ite_true, Function.comp_def] using measurable_inr.comp measurable_snd
  · simpa only [insert, h, ite_false, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst.snd

def cumulative : ℕ → Ω → State (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
    (Pending := Pending) (History := History)
  | 0 => fun ω ↦ (entering E D.pending D.history ω, fun _ ↦ Sum.inl ())
  | k + 1 => fun ω ↦ insert k (cumulative k ω, decode E D k (code E D k ω))

theorem cumulative_measurable (k : ℕ) : Measurable (cumulative E D k) := by
  induction k with
  | zero =>
    exact (entering_measurable E D.pending_measurable D.history_measurable).prodMk
      (Measurable.of_eval fun _ ↦ measurable_const)
  | succ k ih =>
    exact (insert_measurable k).comp
      (ih.prodMk ((decode_measurable E D k).comp (code_measurable E D k)))

def edge (k : ℕ) := updatedKernel
  (recordKernel μ (cumulative E D k) (code E D k) (decode E D k)) (insert k)

instance edge_probability (k : ℕ) : IsMarkovKernel (edge E D k) := by
  have := recordKernel_probability μ (cumulative E D k) (code E D k)
    (decode_measurable E D k)
  exact updatedKernel_probability _ (insert_measurable k)

def law (k : ℕ) := iteratedHistoryLaw (μ.map (cumulative E D 0)) (edge E D) k

/-- Finite-depth composition is proved on the actual changing complete
native histories. Infinite waits are retained in each chunk's exit/record. -/
theorem law_actual (k : ℕ) : law E D k = μ.map (cumulative E D k) :=
  iteratedUpdatedHistory_actual (cumulative E D) (code E D) (decode E D) insert
    (cumulative_measurable E D) (code_measurable E D) (decode_measurable E D)
    insert_measurable (fun _ _ ↦ rfl) k

instance law_probability (k : ℕ) : IsProbabilityMeasure (law E D k) := by
  rw [law_actual]
  infer_instance

theorem chunk_actual (k : ℕ) (ω : Ω) :
    decode E D k (code E D k ω) =
      ((D.entry k ω, D.exit k ω), E.observed.offerRecord (D.entry k) (D.exit k)
        (fun _ ↦ ()) (D.entryBefore k) (D.deadlineClosed k) ω) := by
  change (_, _) = (_, _)
  refine Prod.ext rfl ?_
  exact congrFun (E.observed.decodeOffer_identifies _ (D.entry k) (D.exit k)
    (fun _ ↦ ()) (D.entryBefore k) (D.deadlineClosed k)) ω

/-- Native binding is derived for each edge of the same continuing E;
writers, inputs, actual returns and original rows are never frozen. -/
theorem edge_binding (floor : FloorOnly E) (k : ℕ) :
    NativeBinding E D.pending D.history (D.entry k) (D.exit k) (fun _ ↦ ())
      (D.entryBefore k) (D.deadlineClosed k) :=
  native_binding E D.pending D.history (D.entry k) (D.exit k) (fun _ ↦ ())
    (D.entryBefore k) (D.deadlineClosed k) floor D.pending_measurable
      D.history_measurable (D.entry_measurable k) (D.exit_measurable k) measurable_const

/-- A supplied game-interface decoder is a read of the computed complete
sequence, not a supplied probability law. It may classify failures; the
parent law still retains all of them. -/
theorem terminal_actual {L : Type*} [MeasurableSpace L]
    (read : State (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (Pending := Pending) (History := History) → L) (hr : Measurable read) :
    (law E D D.depth).map read = μ.map (read ∘ cumulative E D D.depth) := by
  rw [law_actual, Measure.map_map hr (cumulative_measurable E D D.depth)]

end
end MindFormal.A630GameLearning.Sequential
