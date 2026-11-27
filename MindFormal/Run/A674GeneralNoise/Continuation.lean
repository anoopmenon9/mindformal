import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Run.GroupsWorld.CompleteInstruments
import MindFormal.Tools.A674GeneralNoise.Times

set_option linter.style.header false

/-! General supplied continuations on their original finite Brownian ground.

Takes: the printed well-posed native continuation (`CompleteExperiment`),
with its actual equations, original predictable rows, native IV/V selection,
entering clocks and pulses, and strict-past causal input world. A finite
constructor index, a successful role event, and a conditional encounter law
are not inputs. `FloorOnly` specifies the equations' ordinary reflection.

Provides: the computed native record and its restriction, actual causal
receipts, original-loading identification, and a probability kernel for the
decoded encounter conditioned on the *entire* supplied entering information.
That information explicitly retains every physical coordinate, both clocks,
pulses, pending deliveries and unrestricted causal world history. The last
two types are arbitrary measurable spaces, not finite sufficient-state codes.

Instantiation: a consumer supplies its already specified native continuation
and the actual measurable pending/history variables, then uses `bind` and
`binding` with its observation interval and measurable marks. New realization
claims must first construct that continuation from their primitive data;
this adapter is not an existence oracle. Conditional disintegration is proved
here, not a restart solver or a state-only/strong-Markov assertion. -/

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Activity has only its zero floor. Links and vector values have neither
boundary; trace motion already has zero push in the native equations. -/
structure FloorOnly (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) : Prop where
  activity : ∀ a i, (E.normal.range a).lower (.inr (.inl i)) = some 0
  upper : ∀ a c, (E.normal.range a).upper c = none
  links : ∀ a i j, (E.normal.range a).lower (.inl (i, j)) = none
  values : ∀ a i b v, (E.normal.range a).lower (.inr (.inr (.inl (i, b, v)))) = none

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def activityMargin (t : ℝ≥0) (ω : Ω) (a : A) (i : Fin (N a)) : ℝ :=
  GivenCompleteHistory.activity E.observed a t ω i - (E.observed.member a).reads.awarenessBar

theorem activityMargin_continuous (ω : Ω) (a : A) (i : Fin (N a)) :
    Continuous fun t ↦ activityMargin E t ω a i :=
  (GivenCompleteHistory.activity_continuous E.observed a ω i).sub continuous_const

theorem activityMargin_adapted (a : A) (i : Fin (N a)) :
    StronglyAdapted ℱ (fun t ω ↦ activityMargin E t ω a i) := fun t ↦
  (GivenCompleteHistory.activity_adapted E.observed a i t).sub stronglyMeasurable_const

variable {Pending WorldHistory : Type*} [MeasurableSpace Pending] [MeasurableSpace WorldHistory]

def entering (pending : Ω → Pending) (history : Ω → WorldHistory) (ω : Ω) :=
  ((fun a ↦ E.observed.path a 0 ω),
    ((fun a ↦ E.observed.release a ω),
      ((fun a ↦ E.observed.pulseRemaining a ω), (pending ω, history ω))))

theorem entering_measurable {pending : Ω → Pending} {history : Ω → WorldHistory}
    (hp : Measurable pending) (hh : Measurable history) :
    Measurable (entering E pending history) :=
  (Measurable.of_eval fun a ↦ ((E.observed.adapted a 0).mono (ℱ.le 0)).measurable).prodMk
    ((Measurable.of_eval fun a ↦ (E.observed.release_measurable a).mono (ℱ.le 0) le_rfl).prodMk
      ((Measurable.of_eval fun a ↦ (E.observed.pulse_measurable a).mono (ℱ.le 0) le_rfl).prodMk
        (hp.prodMk hh)))

variable {Mark : Type*} [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]

/-- The coding is constructed from actual progressive receipts. The kernel
is the disintegration of the actual complete decoded encounter, conditional
on all entering data, with no identification or law supplied by the caller. -/
def bind (pending : Ω → Pending) (history : Ω → WorldHistory)
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool) :=
  E.observed.offerKernel (Classical.choice E.observed.exists_inputCoding)
    (entering E pending history) entry exit marks entryBefore deadlineClosed

theorem binding {pending : Ω → Pending} {history : Ω → WorldHistory}
    {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (hp : Measurable pending) (hh : Measurable history)
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks)
    (entryBefore deadlineClosed : Bool) :
    IsMarkovKernel (bind E pending history entry exit marks entryBefore deadlineClosed) ∧
    (μ.map (entering E pending history)) ⊗ₘ
        bind E pending history entry exit marks entryBefore deadlineClosed =
      μ.map (fun ω ↦ (entering E pending history ω,
        E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω)) ∧
    (∀ t H : ℝ≥0, t ≤ H → ∀ ω,
      E.observed.input t ω = E.receipts.emit t
        (fun a ↦ actionPast t (E.observed.records H ω a false).val) ω) ∧
    (∀ S T : ℝ≥0, S ≤ T → ∀ ω a,
      E.observed.records S ω a = cutClocks S (E.observed.records T ω a)) ∧
    (∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a i j,
      (E.equations.window k).rows a i j (t, ω) =
        if t ≤ (E.equations.window k).time ω then
          (E.observed.member a).amplitude
            (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) i j
        else 0) := by
  refine ⟨E.observed.offerKernel_probability _ _ _ _ _ _ _,
    E.observed.offerKernel_jointlaw _ (entering_measurable E hp hh) ha hb hm _ _,
    ?_, ?_, GivenCompleteHistory.original_loading E⟩
  · intro t H ht ω
    rw [E.receipts.actual]
    congr 1
    funext a
    exact E.observed.actionPast_horizon (Nat.le_ceil t) ht ω a
  · intro S T hST ω a
    exact E.records_restrict hST ω a

theorem conditional_read {pending : Ω → Pending} {history : Ω → WorldHistory}
    {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (hp : Measurable pending) (hh : Measurable history)
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks)
    (entryBefore deadlineClosed : Bool)
    (f : OfferRecord A N n V Λ Mark → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    μ[fun ω ↦ f (E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω) |
      MeasurableSpace.comap (entering E pending history) inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂bind E pending history entry exit marks entryBefore deadlineClosed
        (entering E pending history ω) :=
  E.observed.offerKernel_conditional_bounded _ (entering_measurable E hp hh)
    ha hb hm entryBefore deadlineClosed f hf hC

end
end MindFormal.A674GeneralNoise
