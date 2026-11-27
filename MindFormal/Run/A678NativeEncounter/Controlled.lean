import MindFormal.Run.A678NativeEncounter.Encounter

set_option linter.style.header false
set_option maxSynthPendingDepth 64
set_option synthInstance.maxSize 10000

/-! Complete controlled records of supplied native experiments. A control
may be an arbitrary history-dependent probing policy. It is represented by
its complete continuation and strict-past receipt rule, not a finite matrix.
All finite prefixes below use the very same continuation and actual records. -/
namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {Control Opp Pending History Mark S Y : Type*}
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark]
  [MeasurableSpace S] [MeasurableSpace Y]

/-- Native continuations for the declared controlled experiments under
each pure opposing profile. Preparation, hidden-state averaging, all
adaptive probes and actual-act returns are specified by these experiments.
`observe` is the declared complete received-record instrument. It can retain
the entire countable family of full raw-stream records; it need not be finite. -/
structure ControlledFamily where
  experiment : Control → Opp → CompleteExperiment
    (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  floor : ∀ e q, FloorOnly (experiment e q)
  instrument : Control → Opp → ℕ → Instrument
    (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark)
  initial : Control → Opp → Ω → S
  initial_measurable : ∀ e q, Measurable (initial e q)
  observe : Control → (S × (ℕ → OfferRecord A N n V Λ Mark)) → Y
  observe_measurable : ∀ e, Measurable (observe e)

namespace ControlledFamily
variable (F : ControlledFamily (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
  (hB := hB) (Control := Control) (Opp := Opp)
  (Pending := Pending) (History := History) (Mark := Mark) (S := S) (Y := Y))

abbrev Record := OfferRecord A N n V Λ Mark
abbrev Prefix := S × (ℕ → Unit ⊕ Record (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) (Mark := Mark))

def record (e : Control) (q : Opp) (k : ℕ) :=
  (F.instrument e q k).record (F.experiment e q)

theorem record_measurable (e : Control) (q : Opp) (k : ℕ) :
    Measurable (F.record e q k) :=
  (F.instrument e q k).measurable_record (F.experiment e q)

def completeRecord (e : Control) (q : Opp) (ω : Ω) : Y :=
  F.observe e (F.initial e q ω, fun k ↦ F.record e q k ω)

theorem completeRecord_measurable (e : Control) (q : Opp) :
    Measurable (F.completeRecord e q) :=
  (F.observe_measurable e).comp
    ((F.initial_measurable e q).prodMk (Measurable.of_eval (F.record_measurable e q)))

/-- The record channel is computed from actual original native paths. -/
def channel [MeasurableSpace Opp] [MeasurableSingletonClass Opp] [Countable Opp]
    (e : Control) : Kernel Opp Y where
  toFun q := μ.map (F.completeRecord e q)
  measurable' := measurable_of_countable _

instance channel_probability [MeasurableSpace Opp] [MeasurableSingletonClass Opp]
    [Countable Opp] (e : Control) : IsMarkovKernel (F.channel e) where
  isProbabilityMeasure q := by change IsProbabilityMeasure (μ.map _); infer_instance

def append (k : ℕ) (p : Prefix (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) (Mark := Mark) (S := S) × Record (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (Mark := Mark)) :=
  (p.1.1, fun j ↦ if j = k then Sum.inr p.2 else p.1.2 j)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem append_measurable (k : ℕ) : Measurable (append (A := A) (N := N)
    (n := n) (V := V) (Λ := Λ) (Mark := Mark) (S := S) k) := by
  unfold append
  apply measurable_fst.fst.prodMk
  apply Measurable.of_eval
  intro j
  by_cases hj : j = k
  · simpa only [hj, ite_true, Function.comp_def] using measurable_inr.comp measurable_snd
  · simpa only [hj, ite_false, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst.snd

def past (e : Control) (q : Opp) : ℕ → Ω →
    Prefix (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (Mark := Mark) (S := S)
  | 0, ω => (F.initial e q ω, fun _ ↦ Sum.inl ())
  | k + 1, ω => append k (past e q k ω, F.record e q k ω)

theorem past_measurable (e : Control) (q : Opp) (k : ℕ) :
    Measurable (F.past e q k) := by
  induction k with
  | zero => exact (F.initial_measurable e q).prodMk measurable_const
  | succ k ih => exact (append_measurable k).comp (ih.prodMk (F.record_measurable e q k))

def code (e : Control) (q : Opp) (k : ℕ) : Ω → OfferCode A N n V Λ Mark :=
  let r := (F.experiment e q).observed
  let D := F.instrument e q k
  r.offerCode (Classical.choice r.exists_inputCoding) D.entry D.exit D.marks

def decode (e : Control) (q : Opp) (k : ℕ) :
    OfferCode A N n V Λ Mark → OfferRecord A N n V Λ Mark :=
  let r := (F.experiment e q).observed
  let D := F.instrument e q k
  decodeOffer (Classical.choice r.exists_inputCoding).decode D.entryBefore D.deadlineClosed

theorem code_measurable (e : Control) (q : Opp) (k : ℕ) :
    Measurable (F.code e q k) :=
  (F.experiment e q).observed.measurable_offerCode _
    (F.instrument e q k).entry_measurable (F.instrument e q k).exit_measurable
    (F.instrument e q k).marks_measurable

theorem decode_measurable (e : Control) (q : Opp) (k : ℕ) :
    Measurable (F.decode e q k) :=
  measurable_decodeOffer
    (Classical.choice (F.experiment e q).observed.exists_inputCoding).measurable_decode _ _

theorem decode_identifies (e : Control) (q : Opp) (k : ℕ) :
    F.decode e q k ∘ F.code e q k = F.record e q k :=
  (F.experiment e q).observed.decodeOffer_identifies _ _ _ _ _ _

set_option maxHeartbeats 1200000 in
-- Elaborating the nested complete-record kernel needs the additional budget.
/-- The extra elaboration budget handles the nested complete-record kernel.
Every finite prefix of the full controlled record has the iterated
actual conditional-history law. The starting information S is arbitrary,
and prefix length is unrestricted; no bounded-memory world is substituted. -/
theorem iterated_actual [StandardBorelSpace Mark] [Nonempty Mark] (e : Control) (q : Opp) (m : ℕ) :
    iteratedHistoryLaw (μ.map (F.past e q 0)) (fun k ↦
      updatedKernel (recordKernel μ (F.past e q k) (F.code e q k) (F.decode e q k))
        (append k)) m = μ.map (F.past e q m) := by
  apply iteratedUpdatedHistory_actual (F.past e q) (F.code e q) (F.decode e q)
    append (F.past_measurable e q) (F.code_measurable e q) (F.decode_measurable e q)
    append_measurable
  intro k ω
  rw [show F.decode e q k (F.code e q k ω) = F.record e q k ω from
    congrFun (F.decode_identifies e q k) ω]
  rfl

end ControlledFamily
end
end MindFormal.A678NativeEncounter
