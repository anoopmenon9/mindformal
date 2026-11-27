import MindFormal.Run.CompanionFoundations.Continuation
import MindTag
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.CompanionFoundations
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld A759CompleteRestart A699Shared
open scoped NNReal
section Cut
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]
  {respond : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
    ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N}
  {I : Instrument A N n V Λ Zw Ξ Rec}

/-- 04.3.5, ORDER L862. At every finite cut of any complete admitted native
experiment with its original finite Brownian sources and activity-only zero
floor, complete initial/coefficient/loading/causal matching in the supplied
pathwise well-posed native coupling gives the identical maximal continuation,
complete continuation record and every coordinate's write increment. The
entering data include both releases and live pulses and the retained world;
the same conditional world realization is coupled, without independence.
`CutNative` exposes II/III/D4, original rows, both clocks and strict-past input.
The native relation of the actual experiment is proved, not supplied. -/
@[clause "04.3" 5]
theorem result_04_3_5
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    (P : WellPosed hB E.observed.member respond I)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (Y : ObservedContinuation μ (cutFiltration hσ) A N n V Λ J)
    (z : Ω → MindsEntering A N n V Λ × Zw) (ξ : Ω → Ξ)
    (hz : Measurable[hσ.measurableSpace] z) (hξ : Measurable ξ)
    (hx : ∀ ω, (z ω).1 = entering (cutObserved E.observed hσ) ω)
    (hy : ∀ ω, (z ω).1 = entering Y ω)
    (hw : ∀ t h ω, cutEmit E.observed E.receipts σ t h ω = respond t (z ω) (ξ ω) h)
    (hny : CutNative hB E.observed.member hσ Y (fun t h ω ↦ respond t (z ω) (ξ ω) h)) :
    ∀ᵐ ω ∂μ, contRecord (cutObserved E.observed hσ) ω = contRecord Y ω ∧
      (∀ a t, (cutObserved E.observed hσ).path a t ω = Y.path a t ω) ∧
      ∀ a t c, (cutObserved E.observed hσ).path a t ω c -
        (cutObserved E.observed hσ).path a 0 ω c = Y.path a t ω c - Y.path a 0 ω c :=
  actual_native_coupled E floor P hσ Y z ξ hz hξ hx hy hw hny

/-- 07.5.2, ORDER L862. Matching the complete causal continuation data of a
native history gives the same common-driver continuation and future record.
This is the supplied native well-posedness domain, with its original full
loadings, zero activity floor, uncapped signed W/v, both entering clocks,
live attention, world state and conditional exogenous realization. No
sufficiency of a physical-state projection or independent future world is
assumed. Native equations after the actual finite cut are derived. -/
@[clause "07.5" 2]
theorem result_07_5_2
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    (P : WellPosed hB E.observed.member respond I)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (Y : ObservedContinuation μ (cutFiltration hσ) A N n V Λ J)
    (z : Ω → MindsEntering A N n V Λ × Zw) (ξ : Ω → Ξ)
    (hz : Measurable[hσ.measurableSpace] z) (hξ : Measurable ξ)
    (hx : ∀ ω, (z ω).1 = entering (cutObserved E.observed hσ) ω)
    (hy : ∀ ω, (z ω).1 = entering Y ω)
    (hw : ∀ t h ω, cutEmit E.observed E.receipts σ t h ω = respond t (z ω) (ξ ω) h)
    (hny : CutNative hB E.observed.member hσ Y (fun t h ω ↦ respond t (z ω) (ξ ω) h)) :
    ∀ᵐ ω ∂μ, contRecord (cutObserved E.observed hσ) ω = contRecord Y ω ∧
      (∀ a t, (cutObserved E.observed hσ).path a t ω = Y.path a t ω) ∧
      ∀ a t c, (cutObserved E.observed hσ).path a t ω c -
        (cutObserved E.observed hσ).path a 0 ω c = Y.path a t ω c - Y.path a 0 ω c :=
  actual_native_coupled E floor P hσ Y z ξ hz hξ hx hy hw hny
end Cut

section Coefficients
open ItoFiltration
variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 04.10.3, ORDER L862. For the supplied pathwise-unique finite-horizon
native protocols, equal complete drives, primary delivery and original
diffusion loading as functions on each common stopped state domain give
identical coupled physical paths. The freely quantified coefficient arguments
may encode different realized modes and causal histories throughout the
finite event sequence. The full II/III/D4 drift and pooled activity are
computed from those identities. Both realizations use the same initial state,
original Brownian family and activity-only floor; W/v are signed and uncapped.
Existence or source-match realizability is not asserted by this conditional
clause, and neither equality of paths nor a successful event is a premise. -/
@[clause "04.10" 3]
theorem result_04_10_3
    (d : MindDriftData C n V Λ)
    (c₀ c₁ : HSLocalCoeff ℱ (CoordinateIndex C n V Λ) J)
    {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
    (r₀ : c₀.Realization hB H (.floor mindFloor) s₀)
    (r₁ : c₁.Realization hB H (.floor mindFloor) s₀)
    (u₀ u₁ q₀ q₁ : ℝ≥0 × Ω → MindState C n V Λ → C → ℝ)
    (D : ℝ≥0 × Ω → Set (MindState C n V Λ))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hD : ∀ᵐ z ∂(predMeasure ℱ μ H), z ∈ stopSet τ → r₀.path z.1 z.2 ∈ D z)
    (hn₀ : ∀ z s, s ∈ D z → c₀.drift z s = assembledDrift d (u₀ z s) (q₀ z s) s)
    (hn₁ : ∀ z s, s ∈ D z → c₁.drift z s = assembledDrift d (u₁ z s) (q₁ z s) s)
    (he : ∀ z s, s ∈ D z → ∀ i, drive d (u₀ z s) (q₀ z s) s i =
      drive d (u₁ z s) (q₁ z s) s i)
    (hk : ∀ z s, s ∈ D z → d.reward (u₀ z s) = d.reward (u₁ z s))
    (hΓ : ∀ z s, s ∈ D z → c₀.amp z s = c₁.amp z s) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r₀.path t ω = r₁.path t ω :=
  source_matched_until d c₀ c₁ r₀ r₁ u₀ u₁ q₀ q₁ D hτ hnull hD hn₀ hn₁ he hk hΓ
end Coefficients
end
end MindFormal.CompanionFoundations
