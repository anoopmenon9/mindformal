import MindFormal.Run.GroupsWorld.CompleteSignals
import MindFormal.Tools.GroupsWorld.BoundaryRange
import MindFormal.Tools.GroupsWorld.RowStopping
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! The separate complete-experiment route. A native process is already
specified on its original Brownian ground. Its actual stopped equations,
normal pushes and causal receipt identity are premises; its records and
conditional law are computed conclusions. No fixed-history receipt bounds,
primitive-solver extension or desired record identity is a premise. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace ObservedContinuation
variable (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- A stopped native equation, with its predictable representatives against
all original sources. Representative agreement is only a time-a.e. condition;
raw input values and native records retain every point value. -/
structure EquationWindow (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) where
  time : Ω → ℝ≥0
  stopping : IsStoppingTime ℱ (fun ω ↦ (time ω : WithTop ℝ≥0))
  time_le : ∀ ω, time ω ≤ H
  drift : (a : A) → ℝ≥0 × Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)
  drift_predictable : ∀ a, StronglyMeasurable[ℱ.predictable] (drift a)
  drift_square : ∀ a, MemLp (drift a) 2 (predMeasure ℱ μ H)
  rows : (a : A) → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → OriginalRow ℱ μ H J
  drift_native : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)), ∀ a,
    drift a (t, ω) = if t ≤ time ω then
      assembledDrift (r.member a).drift (r.input t ω a) (r.rawMode t ω a) (r.path a t ω)
      else 0
  rows_native : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)), ∀ a i j,
    rows a i j (t, ω) = if t ≤ time ω then
      (r.member a).amplitude (r.path a t ω, r.input t ω a, r.rawMode t ω a) i j else 0
  equation : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H →
    r.path a (min t (time ω)) ω = r.path a 0 ω + driftPath (drift a) H t ω +
      r.push a (min t (time ω)) ω + fun i ↦ rowCont hB H (rows a i) t ω

/-- Countably many original stopped windows exhaust every finite time.
Their martingale rows need not be globally square integrable without stops. -/
structure NativeEquations (hB : BrownianFiltration μ ℱ B) where
  window : ∀ k : ℕ, r.EquationWindow hB k
  coverage : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ, T ≤ (window k).time ω

/-- Literal normal-reflection conditions for the given complete process. -/
structure NormalPush where
  range : (a : A) → ProductRange (CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
  lower : (a : A) → ℝ≥0 → Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)
  upper : (a : A) → ℝ≥0 → Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)
  lower_adapted : ∀ a, StronglyAdapted ℱ (lower a)
  upper_adapted : ∀ a, StronglyAdapted ℱ (upper a)
  lower_continuous : ∀ a ω, Continuous fun t ↦ lower a t ω
  upper_continuous : ∀ a ω, Continuous fun t ↦ upper a t ω
  lower_monotone : ∀ᵐ ω ∂μ, ∀ a i, Monotone fun t ↦ lower a t ω i
  upper_monotone : ∀ᵐ ω ∂μ, ∀ a i, Monotone fun t ↦ upper a t ω i
  zero : ∀ᵐ ω ∂μ, ∀ a, lower a 0 ω = 0 ∧ upper a 0 ω = 0
  net : ∀ᵐ ω ∂μ, ∀ a t, r.push a t ω = lower a t ω - upper a t ω
  physical_range : ∀ᵐ ω ∂μ, ∀ a t, (range a).Contains (r.path a t ω)
  lower_absent : ∀ᵐ ω ∂μ, ∀ a i, (range a).lower i = none → ∀ t, lower a t ω i = 0
  upper_absent : ∀ᵐ ω ∂μ, ∀ a i, (range a).upper i = none → ∀ t, upper a t ω i = 0
  lower_support : ∀ᵐ ω ∂μ, ∀ a i b, (range a).lower i = some b →
    ∀ s t, s ≤ t → (∀ v ∈ Icc s t, b < r.path a v ω i) → lower a s ω i = lower a t ω i
  upper_support : ∀ᵐ ω ∂μ, ∀ a i b, (range a).upper i = some b →
    ∀ s t, s ≤ t → (∀ v ∈ Icc s t, r.path a v ω i < b) → upper a s ω i = upper a t ω i
  trace_zero : ∀ᵐ ω ∂μ, ∀ a t i l, r.push a t ω (.inr (.inr (.inr (i, l)))) = 0

/-- A causal world may be well posed only for its actual histories. Joint
progressive specification is retained; no counterfactual boundedness follows. -/
structure CausalReceipts where
  emit : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) → Ω → GroupInput A N
  progressive : ∀ H : ℝ≥0,
    Measurable[(inferInstance : MeasurableSpace (Iic H)).prod
      ((inferInstance : MeasurableSpace (ActionHistories A N)).prod (ℱ H))]
      (fun p : Iic H × (ActionHistories A N × Ω) ↦
        emit p.1 (fun a ↦ actionPast p.1 (p.2.1 a).val) p.2.2)
  actual : ∀ t ω, r.input t ω = emit t
    (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) ω

omit [Countable J] in
theorem offerKernel_conditional_bounded {X Mark : Type*} [MeasurableSpace X]
    [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
    (c : r.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool)
    (f : OfferRecord A N n V Λ Mark → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    μ[fun ω ↦ f (r.offerRecord entry exit marks entryBefore deadlineClosed ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂r.offerKernel c enter entry exit marks
        entryBefore deadlineClosed (enter ω) := by
  apply r.offerKernel_conditional_read c he ha hb hm entryBefore deadlineClosed f
    hf.stronglyMeasurable
  exact Integrable.of_bound
    (hf.comp (r.measurable_offerRecord ha hb hm _ _)).aestronglyMeasurable C
    (.of_forall fun ω ↦ hC _)

end ObservedContinuation

/-- The well-posed complete-experiment consumer supplies a native process,
not solver hypotheses. There are no record, decoding or conditional-law fields. -/
structure CompleteExperiment (hB : BrownianFiltration μ ℱ B) where
  observed : ObservedContinuation μ ℱ A N n V Λ J
  admitted : ∀ a, HSInstanceAdmission (observed.member a)
  equations : observed.NativeEquations hB
  normal : observed.NormalPush
  receipts : observed.CausalReceipts

namespace CompleteExperiment
variable {hB : BrownianFiltration μ ℱ B} (E : CompleteExperiment (A := A)
  (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
/-- Both native clock records are derived from the actual physical path,
including inherited releases; restriction holds on the original ground. -/
theorem records_restrict {S T : ℝ≥0} (hST : S ≤ T) (ω : Ω) (a : A) :
    E.observed.records S ω a = cutClocks S (E.observed.records T ω a) :=
  E.observed.records_prefix hST ω a

end CompleteExperiment
end
end MindFormal.GroupsWorld
