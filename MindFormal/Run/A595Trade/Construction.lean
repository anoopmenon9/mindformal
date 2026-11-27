import MindFormal.Run.A595Trade.World
import MindFormal.Run.GroupsWorld.ObservedPrimitive
set_option linter.style.header false

/-! The shared finite-source existence arm. Given-history consumers keep
their arbitrary original source type. Here the installed primitive group
constructor runs all admitted members, both clocks and causal deliveries. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

def tradeGroup (member : (a : Fin N) → EquationInstance (M a) (n a) (V a) (Λ a) J)
    (admission : ∀ a, HSInstanceAdmission (member a))
    (start : (a : Fin N) → Ω → MindState (Fin (M a)) (n a) (V a) (Λ a))
    (known : ∀ a, StronglyMeasurable[ℱ 0] (start a))
    (physical : ∀ a, ∀ᵐ ω ∂μ, PhysicalMindState (start a ω))
    (release : (a : Fin N) → Ω → Bool → ℝ≥0)
    (hr : ∀ a, Measurable[ℱ 0] (release a))
    (pulse : (a : Fin N) → Ω → Fin (M a) → ℝ≥0)
    (hp : ∀ a, Measurable[ℱ 0] (pulse a))
    (offers : List (Ticket M)) (initial : Ledger N)
    (delivery : Ledger N → GroupInput (Fin N) M)
    (hn : ∀ s, 0 ≤ delivery s)
    (ho : ∀ s a i, i ∉ (member a).sensed → delivery s a i = 0) :
    PrimitiveGroup μ ℱ (Fin N) M n V Λ J where
  member := member
  admission := admission
  start := start
  start_measurable := known
  start_physical := physical
  release := release
  release_measurable := hr
  pulseRemaining := pulse
  pulse_measurable := hp
  world := ledgerWorld μ ℱ (fun a ↦ (member a).sensed) offers initial delivery hn ho

theorem tradeGroup_native_exists [ℱ.IsRightContinuous]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ E : Set Ω, μ E = 0 → MeasurableSet[ℱ 0] E)
    (G : PrimitiveGroup μ ℱ (Fin N) M n V Λ J) :
    ∃ r : PrimitiveGroup.NativeContinuation G hB, Nonempty r.Regulator := by
  obtain ⟨r⟩ := G.exists_native_continuation hB hnull
  exact ⟨r, r.exists_regulator hnull⟩

/-- Actual native continuation of the constructed legal ledger world.
Its returned input equals the public sensory encoding of settlement on
strictly past native action records; no read/quote/assent outcome is given. -/
theorem legal_native_continuation [ℱ.IsRightContinuous]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ E : Set Ω, μ E = 0 → MeasurableSet[ℱ 0] E)
 (member : (a : Fin N) → EquationInstance (M a) (n a) (V a) (Λ a) J)
    (admission : ∀ a, HSInstanceAdmission (member a))
    (start : (a : Fin N) → Ω → MindState (Fin (M a)) (n a) (V a) (Λ a))
    (known : ∀ a, StronglyMeasurable[ℱ 0] (start a))
    (physical : ∀ a, ∀ᵐ ω ∂μ, PhysicalMindState (start a ω))
    (release : (a : Fin N) → Ω → Bool → ℝ≥0)
    (hr : ∀ a, Measurable[ℱ 0] (release a))
    (pulse : (a : Fin N) → Ω → Fin (M a) → ℝ≥0)
    (hp : ∀ a, Measurable[ℱ 0] (pulse a))
    (offers : List (Ticket M)) (initial : Ledger N)
    (delivery : Ledger N → GroupInput (Fin N) M)
    (hn : ∀ s, 0 ≤ delivery s)
    (ho : ∀ s a i, i ∉ (member a).sensed → delivery s a i = 0) :
    ∃ r : PrimitiveGroup.NativeContinuation
      (tradeGroup member admission start known physical release hr pulse hp
        offers initial delivery hn ho) hB,
      ∃ L : r.Regulator,
        (∀ t H : ℝ≥0, t ≤ H → ∀ ω,
          L.observed.input t ω = delivery (Ticket.run offers
            (fun a ↦ actionPast t (r.records H ω a false).val) initial)) ∧
        (∀ t H : ℝ≥0, ∀ ω,
          (Ticket.run offers
            (fun a ↦ actionPast t (r.records H ω a false).val) initial).holders.card =
            initial.holders.card ∧
          (∑ a, (Ticket.run offers
            (fun a ↦ actionPast t (r.records H ω a false).val) initial).cash a) =
              ∑ a, initial.cash a) := by
  let G := tradeGroup member admission start known physical release hr pulse hp
    offers initial delivery hn ho
  obtain ⟨r,⟨L⟩⟩ := tradeGroup_native_exists hB hnull G
  refine ⟨r,L,?_,?_⟩
  · intro t H ht ω
    exact r.rawInput_horizon ht ω
  · intro t H ω
    exact Ticket.run_conservation offers _ initial

end
end MindFormal.A595Trade
