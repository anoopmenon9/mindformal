import MindTag
import MindFormal.Run.A678NativeEncounter.Occupation
import MindFormal.Tools.A678NativeEncounter.StationaryTime

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {Pending History Mark : Type*}
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  (D : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))

/-- 19.13.1, OM1; L679. P: the supplied complete well-posed native
continuation and its actual declared encounter instrument, retaining all
entering coordinates, clocks, unfinished pulses, pending deliveries and
arbitrary causal world history. H: only the printed native zero activity
floors and measurable instruments. Supplied proof steps: none. C: the
computed marked law is the actual law; its complete conditional binding
retains native IV/V records and strict-past actual-act returns, and every
finite native segment obeys the full assembled I--III/D4 equations with its
original innovation rows and physical push. Actual received input, focus,
all relation writers and value kinds/horizons occur in those same writers.
No finite-memory solver, chosen successful encounter law or restart is used. -/
@[clause "19.13" 1]
theorem result_19_13_1_L679 (floor : FloorOnly E) :
    NativeBinding E D.pending D.history D.entry D.exit D.marks
      D.entryBefore D.deadlineClosed ∧
    D.kernel E ∘ₘ μ.map (D.enter E) = μ.map (D.record E) ∧
    (∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ,
      T ≤ (E.equations.window k).time ω ∧ ∀ a,
      IntegrableOn (GivenCompleteHistory.writer E a ω) (Ioc 0 T)
        MathFin.ItoIntegralL2.timeMeasure ∧ ∀ t : ℝ≥0, t ≤ T →
        E.observed.path a t ω = E.observed.path a 0 ω +
          (∫ s in (0 : ℝ)..(t : ℝ), GivenCompleteHistory.writer E a ω s.toNNReal) +
          E.observed.push a t ω + fun i ↦ GivenCompleteHistory.innovation E k a i ω t) :=
  ⟨D.binding E floor, D.marginal E floor, GivenCompleteHistory.finite_horizon_dynamics E⟩

/-- 19.13.2, OM1.1; L679. P: the complete computed native marked kernel
of that encounter, any invariant entering probability (the formula also
holds without invariance), the actual free flag and any measurable joint
act event. H: positive integrated free mass; all no-act/default marks stay
in the underlying record. Supplied proof steps: none. C: restricting the
complete marked flow to free encounters and normalizing gives a probability
whose event mass is exactly the ratio of the two integrated complete rows.
Arbitrary correlations, forced encounters and the entire retained history
are preserved; neither product acts nor an invariant-law existence is claimed. -/
@[clause "19.13" 2]
theorem result_19_13_2_L679
    (π : Measure (Instrument.Entering (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (Pending := Pending) (History := History))) [IsProbabilityMeasure π]
    (free event : Set (OfferRecord A N n V Λ Mark))
    (hf : MeasurableSet free) (he : MeasurableSet event)
    (positive : 0 < (D.kernel E ∘ₘ π).real free) :
    IsProbabilityMeasure (D.freeLaw E π free) ∧
      (D.freeLaw E π free).real event =
        (∫ z, (D.kernel E z).real (free ∩ event) ∂π) /
          (∫ z, (D.kernel E z).real free ∂π) :=
  D.free_ratio E π free event hf he positive

omit D in
/-- 19.13.4, OM1.1; L679. P: the actual complete native continuation,
arbitrary finite random encounter duration and complete retained information
at each elapsed time. H: measurable actual duration and retained data,
positive finite expected duration and the printed integrability of the
state read. Supplied proof steps: none. C: occupation is a probability and
every signed read is its expected actual elapsed-time integral divided by
expected duration. Every native physical coordinate is retained together
with the declared clocks, pulses, calendar, pending deliveries and causal
history. There is no duration cap, encounter-count replacement or automatic
time-stationarity assertion in this normalization identity. -/
@[clause "19.13" 4]
theorem result_19_13_4_L679 {S : Type*} [MeasurableSpace S]
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) (retained : Ω × ℝ → S)
    (hr : Measurable retained)
    (positive : DurationOccupation.mean μ τ ≠ 0)
    (finite : DurationOccupation.mean μ τ ≠ ∞)
    (f : (((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)
    (hf : Measurable f)
    (hi : Integrable (fun p ↦ f (occupationState E retained p))
      (DurationOccupation.timeMeasure μ τ)) :
    IsProbabilityMeasure (nativeOccupation E τ retained) ∧
    (∫ z, f z ∂nativeOccupation E τ retained) =
      (DurationOccupation.mean μ τ).toReal⁻¹ *
        ∫ ω, ∫ t in Ico 0 (τ ω : ℝ),
          f ((fun a ↦ E.observed.path a t.toNNReal ω), retained (ω, t)) ∂volume ∂μ :=
  ⟨DurationOccupation.occupation_probability μ hτ (measurable_occupationState E hr)
    positive finite, native_occupation_integral E τ hτ retained hr f hf hi⟩

omit D in
/-- 19.13.5, OM1.1; L679. P: stationary native encounters concatenated
on their complete path space, with their full native occupation state.
H: the printed encounter stationarity and actual splicing identity, and
positive finite mean duration. StationaryConcatenation says only invariance
under the encounter shift, not under elapsed-time shifts. Supplied proof
steps: none. C: the normalized occupation has identical bounded measurable
reads after every nonnegative elapsed-time shift. Cancellation of the two
end pieces proves this time stationarity. All retained coordinates, native
clocks/pulses, pending deliveries and causal history stay in the state;
neither fixed durations nor a fresh-source/restart hypothesis is inserted. -/
@[clause "19.13" 5]
theorem result_19_13_5_L679 {S : Type*} [MeasurableSpace S]
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) (retained : Ω × ℝ → S)
    (hr : Measurable retained)
    (C : StationaryConcatenation (μ := μ) τ (occupationState E retained))
    (positive : DurationOccupation.mean μ τ ≠ 0)
    (finite : DurationOccupation.mean μ τ ≠ ∞)
    (f : (((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)
    (hf : Measurable f) (b : ℝ) (hb : ∀ z, ‖f z‖ ≤ b)
    (h : ℝ) (hh : 0 ≤ h) :
    (∫ z, f z ∂DurationOccupation.occupation μ τ
      (fun p ↦ occupationState E retained (p.1, p.2 + h))) =
      ∫ z, f z ∂nativeOccupation E τ retained :=
  stationary_time_reads τ hτ _ (measurable_occupationState E hr) C
    positive finite f hf b hb h hh

end
end MindFormal.A678NativeEncounter
