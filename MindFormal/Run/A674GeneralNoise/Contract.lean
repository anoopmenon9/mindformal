import MindFormal.Run.A674GeneralNoise.Geometry

set_option linter.style.header false

/-! Public general-noise binding, constructed from supplied native processes.

Takes: a well-posed complete native continuation, the equations' ordinary
zero-floor reflection, and measurable actual entering pending deliveries,
causal world history, observation interval and marks. The original loading
may depend on the full state and native input/mode. There is no finite
program, finite memory, constant-loading, desired-law or successful-event
premise. Localization is only for stochastic integration.

Provides: `NativeBinding`, a proved bundle identifying the computed encounter
law, conditional reads, actual strict-past returns, compatible complete IV/V
records, original innovation rows and absence of extra physical regulators.
`original_covariation` and `original_covariance_density` give the common-row
cross covariance, including between compared continuations. The coordinates
retain every writer, all vector values/traces, attention, gain and native acts.

Instantiation: construct a `CompleteExperiment` when the consumer asserts
existence, or pass its printed supplied complete continuation otherwise;
then call `native_binding`. For group comparisons use `Comparison` with the
same ground and the actual isolated removal rule. Entering information may
contain unrestricted history and pending requests; it is not replaced by
ordinary retained state. This is a conditional-law binding, not a universal
solver, a new independent-product law or the complete-history restart theorem.
The latter remains the separate O:A641-complete-history-restart obligation. -/

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {Pending WorldHistory Mark : Type*}
  [MeasurableSpace Pending] [MeasurableSpace WorldHistory]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  (pending : Ω → Pending) (history : Ω → WorldHistory)
  (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
  (entryBefore deadlineClosed : Bool)

/-- A derived binding, never a hypothesis of the construction. -/
structure NativeBinding : Prop where
  probability : IsMarkovKernel (bind E pending history entry exit marks entryBefore deadlineClosed)
  joint : (μ.map (entering E pending history)) ⊗ₘ
      bind E pending history entry exit marks entryBefore deadlineClosed =
    μ.map (fun ω ↦ (entering E pending history ω,
      E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω))
  conditional : ∀ (f : OfferRecord A N n V Λ Mark → ℝ), Measurable f →
    ∀ C : ℝ, (∀ z, ‖f z‖ ≤ C) →
      μ[fun ω ↦ f (E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω) |
        MeasurableSpace.comap (entering E pending history) inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ z, f z ∂bind E pending history entry exit marks entryBefore deadlineClosed
          (entering E pending history ω)
  causal : ∀ t H : ℝ≥0, t ≤ H → ∀ ω,
    E.observed.input t ω = E.receipts.emit t
      (fun a ↦ actionPast t (E.observed.records H ω a false).val) ω
  clocks : ∀ S T : ℝ≥0, S ≤ T → ∀ ω a,
    E.observed.records S ω a = cutClocks S (E.observed.records T ω a)
  original : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a i j,
      (E.equations.window k).rows a i j (t, ω) =
        if t ≤ (E.equations.window k).time ω then
          (E.observed.member a).amplitude
            (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) i j
        else 0
  floor : ∀ᵐ ω ∂μ, ∀ a t,
    (∀ i j, E.observed.push a t ω (.inl (i, j)) = 0) ∧
    (∀ i b v, E.observed.push a t ω (.inr (.inr (.inl (i, b, v)))) = 0) ∧
    (∀ i l, E.observed.push a t ω (.inr (.inr (.inr (i, l)))) = 0) ∧
    (∀ i, E.observed.push a t ω (.inr (.inl i)) = E.normal.lower a t ω (.inr (.inl i)))

theorem native_binding (floor : FloorOnly E)
    (hp : Measurable pending) (hh : Measurable history)
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks) :
    NativeBinding E pending history entry exit marks entryBefore deadlineClosed := by
  obtain ⟨hk, hj, hc, hr, ho⟩ := binding E hp hh ha hb hm entryBefore deadlineClosed
  exact ⟨hk, hj, fun f hf _ hC ↦
    conditional_read E hp hh ha hb hm entryBefore deadlineClosed f hf hC,
    hc, hr, ho, floor_only_push E floor⟩

end
end MindFormal.A674GeneralNoise
