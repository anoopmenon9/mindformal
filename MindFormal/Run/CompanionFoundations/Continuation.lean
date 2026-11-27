import MindFormal.Run.A759CompleteRestart.Restart
import MindFormal.Run.A771GlobalWellPosed.Contract
import MindFormal.Run.GroupsWorld.InputLocality
import MindFormal.Equations.CompanionFoundations.Coefficients
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option linter.unusedFintypeInType false

/-! Complete causal matching uses the installed native coupling, including entering
releases, live pulses, the world's retained information and its conditional data.
The coupling is a supplied pathwise well-posedness hypothesis, not a desired
record identity. The separate stopped comparison permits different u and q. -/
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
  {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
  {respond : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
    ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N}
  {I : Instrument A N n V Λ Zw Ξ Rec}

omit [Fintype J] in
/-- Complete matching on the original ground, at any finite stopping time.
`z` contains every physical coordinate, both releases, live pulses and world
state; `ξ` is the common conditional exogenous realization. The native equations
use every original loading row. No independence of world data is required. -/
theorem native_coupled (P : WellPosed hB memb respond I)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (X Y : ObservedContinuation μ (cutFiltration hσ) A N n V Λ J)
    (z : Ω → MindsEntering A N n V Λ × Zw) (ξ : Ω → Ξ)
    (hz : Measurable[hσ.measurableSpace] z) (hξ : Measurable ξ)
    (hx : ∀ ω, (z ω).1 = entering X ω) (hy : ∀ ω, (z ω).1 = entering Y ω)
    (hnx : CutNative hB memb hσ X (fun t h ω ↦ respond t (z ω) (ξ ω) h))
    (hny : CutNative hB memb hσ Y (fun t h ω ↦ respond t (z ω) (ξ ω) h)) :
    ∀ᵐ ω ∂μ, contRecord X ω = contRecord Y ω ∧
      (∀ a t, X.path a t ω = Y.path a t ω) ∧
      ∀ a t c, X.path a t ω c - X.path a 0 ω c =
        Y.path a t ω c - Y.path a 0 ω c := by
  filter_upwards [P.unique σ hσ X z ξ hz hξ hx hnx,
    P.unique σ hσ Y z ξ hz hξ hy hny] with ω h1 h2
  have hr := congrArg Prod.fst (h1.trans h2.symm)
  have hp : ∀ a t, X.path a t ω = Y.path a t ω := by
    intro a t
    have hh := congrArg (fun p : ContRecord A N n V Λ ↦ p.1.2.1 a t) hr
    simpa [contRecord, ObservedContinuation.offerRecord, offerPath, offerTime,
      ObservedContinuation.pathCode, GroupsWorld.pathCode] using hh
  exact ⟨hr, hp, fun a t c ↦ by rw [hp a t, hp a 0]⟩

/-- First actual native consumer: a complete experiment after an arbitrary
finite cut is identified with any coupled native continuation with its complete
entering data and causal world. Cut equations are derived from the experiment. -/
theorem actual_native_coupled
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
        (cutObserved E.observed hσ).path a 0 ω c = Y.path a t ω c - Y.path a 0 ω c := by
  have hn := actual_cutNative hB E floor hσ
  have he : cutEmit E.observed E.receipts σ = fun t h ω ↦ respond t (z ω) (ξ ω) h :=
    funext fun t ↦ funext fun h ↦ funext fun ω ↦ hw t h ω
  rw [he] at hn
  exact native_coupled P hσ _ Y z ξ hz hξ hx hy hn hny
end Cut

section Coefficients
open ItoFiltration
variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- S4 at freely quantified states on a common stopped domain implies the
same physical continuation. Native modes and causal histories may be different;
their complete drift and loading functions, rather than solutions, are compared.
The original-source realization witnesses supply local pathwise uniqueness. -/
theorem source_matched_until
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
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r₀.path t ω = r₁.path t ω := by
  apply r₀.eq_of_agree_until r₁ hτ hnull
  filter_upwards [hD] with z hz ht
  have hs := hz ht
  exact ⟨(hn₀ z _ hs).trans ((drift_of_source_matching d _ _ _ _ _ (he z _ hs)
    (hk z _ hs)).trans (hn₁ z _ hs).symm), hΓ z _ hs⟩
end Coefficients
end
end MindFormal.CompanionFoundations
