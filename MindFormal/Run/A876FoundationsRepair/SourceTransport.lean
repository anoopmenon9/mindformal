import MindFormal.Run.A876FoundationsRepair.Covariance
import MindFormal.Equations.CompanionFoundations.Coefficients
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

/-! Transport of supplied native protocols. Pathwise uniqueness of the
specified local physical problem is a printed premise of 04.10, unlike
the complete-feedback uniqueness conclusion of 04.3 and 07.5. All equations
below retain their actual, randomly stopped original-source windows. -/
namespace MindFormal.A876FoundationsRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

abbrev ProtocolDrift := (a : A) → ℝ≥0 × Ω →
  MindState (Fin (N a)) (n a) (V a) (Λ a) → MindState (Fin (N a)) (n a) (V a) (Λ a)
abbrev ProtocolLoading := (a : A) → ℝ≥0 × Ω →
  MindState (Fin (N a)) (n a) (V a) (Λ a) →
    CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → J → ℝ
abbrev ProtocolDomain := (a : A) → ℝ≥0 × Ω →
  Set (MindState (Fin (N a)) (n a) (V a) (Λ a))

def protocolDrift (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) : ProtocolDrift (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ) :=
  fun a z x ↦ assembledDrift (E.observed.member a).drift
    (E.observed.input z.1 z.2 a) (E.observed.rawMode z.1 z.2 a) x

def protocolLoading (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) :
    ProtocolLoading (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ) (J := J) :=
  fun a z x ↦ (E.observed.member a).amplitude
    (x, E.observed.input z.1 z.2 a, E.observed.rawMode z.1 z.2 a)

/-- Being a solution on a common stopped domain means that the *existing
native equation windows* have these drift and original loading coefficients
before the stop. Their adapted paths, normal regulators, square integrable
stopped rows and exhausting coverage come from the supplied native run.
No uniform bound or moment of its initial state or raw input is added. -/
structure SolvesOn (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ))
    (b : ProtocolDrift (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ))
    (Γ : ProtocolLoading (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ) (J := J)) : Prop where
  localization : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ, T ≤ (E.equations.window k).time ω ∧
    ∃ R : ℝ, 0 ≤ R ∧ ‖fun a ↦ E.observed.path a 0 ω‖ ≤ R ∧
      ∀ t ≤ T, ‖E.observed.input t ω‖ ≤ R
  domain : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
    E.observed.path a t ω ∈ D a (t, ω)
  drift : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a,
      t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω → t ≤ (E.equations.window k).time ω →
        (E.equations.window k).drift a (t, ω) = b a (t, ω) (E.observed.path a t ω)
  loading : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a i j,
      t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω → t ≤ (E.equations.window k).time ω →
        (E.equations.window k).rows a i j (t, ω) =
          Γ a (t, ω) (E.observed.path a t ω) i j

/-- The printed local physical pathwise-uniqueness premise, formulated for
solutions of *one* coefficient problem on its stopped domain. It contains
no source comparison, event equality, law, or global response identification. -/
def NativePathwiseUniqueOn (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ))
    (b : ProtocolDrift (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ))
    (Γ : ProtocolLoading (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ) (J := J)) : Prop :=
  ∀ (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB),
    A674GeneralNoise.FloorOnly E → A674GeneralNoise.FloorOnly E' →
    SolvesOn E H τ D b Γ → SolvesOn E' H τ D b Γ →
    (∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = E'.observed.path a 0 ω) →
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
      E.observed.path a t ω = E'.observed.path a t ω

theorem native_solves_on
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ))
    (hD : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
      E.observed.path a t ω ∈ D a (t, ω)) :
    SolvesOn E H τ D (protocolDrift E) (protocolLoading E) := by
  refine ⟨?_, hD, ?_, ?_⟩
  · filter_upwards [E.equations.coverage, E.observed.input_locallyBounded] with ω hw hu T
    obtain ⟨k, hk⟩ := hw T
    obtain ⟨U, hU⟩ := hu T
    let R := max ‖fun a ↦ E.observed.path a 0 ω‖ U
    exact ⟨k, hk, R, (norm_nonneg _).trans (le_max_left _ _), le_max_left _ _,
      fun t ht ↦ (hU t ht).trans (le_max_right _ _)⟩
  · intro k
    filter_upwards [(E.equations.window k).drift_native] with ω hω
    filter_upwards [hω] with t ht
    intro a _ _ hs
    simpa only [protocolDrift, ite_eq_left hs] using ht a
  · intro k
    filter_upwards [(E.equations.window k).rows_native] with ω hω
    filter_upwards [hω] with t ht
    intro a i j _ _ hs
    simpa only [protocolLoading, ite_eq_left hs] using ht a i j

/-- Coefficient transport is carried out separately on every actual random
window, retaining the same drift integrals, original Brownian rows, normal
push and covering stops. Thus no passage of unstopped L² bounds is used. -/
theorem native_coefficient_transport
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ)}
    {b b' : ProtocolDrift (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ)}
    {Γ Γ' : ProtocolLoading (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ) (J := J)}
    (hn : SolvesOn E H τ D b Γ)
    (hb : ∀ a z x, x ∈ D a z → b a z x = b' a z x)
    (hΓ : ∀ a z x, x ∈ D a z → Γ a z x = Γ' a z x) :
    SolvesOn E H τ D b' Γ' := by
  refine ⟨hn.localization, hn.domain, ?_, ?_⟩
  · intro k
    filter_upwards [hn.domain, hn.drift k] with ω hD hω
    filter_upwards [hω] with t ht
    intro a hH hτ hs
    exact (ht a hH hτ hs).trans (hb a (t, ω) _ (hD a t hH hτ))
  · intro k
    filter_upwards [hn.domain, hn.loading k] with ω hD hω
    filter_upwards [hω] with t ht
    intro a i j hH hτ hs
    exact (ht a i j hH hτ hs).trans
      (congrFun (congrFun (hΓ a (t, ω) _ (hD a t hH hτ)) i) j)

/-- Actual native source protocols may have different modes and histories.
S4 is tested at every free state in their common stopped domain, using the
complete primary delivery and all original loading entries. -/
theorem native_source_matched_until
    (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) (floor' : A674GeneralNoise.FloorOnly E')
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (_hτ : IsStoppingTime ℱ τ)
    (D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ))
    (hp : NativePathwiseUniqueOn (hB := hB) H τ D (protocolDrift E) (protocolLoading E))
    (hD : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
      E.observed.path a t ω ∈ D a (t, ω))
    (hD' : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
      E'.observed.path a t ω ∈ D a (t, ω))
    (h0 : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = E'.observed.path a 0 ω)
    (hm : E'.observed.member = E.observed.member)
    (he : ∀ a z x, x ∈ D a z → ∀ i,
      CompanionFoundations.drive (E.observed.member a).drift
        (E.observed.input z.1 z.2 a) (E.observed.rawMode z.1 z.2 a) x i =
      CompanionFoundations.drive (E.observed.member a).drift
        (E'.observed.input z.1 z.2 a) (E'.observed.rawMode z.1 z.2 a) x i)
    (hk : ∀ a z x, x ∈ D a z →
      (E.observed.member a).drift.reward (E.observed.input z.1 z.2 a) =
      (E.observed.member a).drift.reward (E'.observed.input z.1 z.2 a))
    (hΓ : ∀ a z x, x ∈ D a z → protocolLoading E a z x = protocolLoading E' a z x) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
      E.observed.path a t ω = E'.observed.path a t ω := by
  have hn := native_solves_on E H τ D hD
  have hn' := native_solves_on E' H τ D hD'
  have hb : ∀ a z x, x ∈ D a z → protocolDrift E' a z x = protocolDrift E a z x := by
    intro a z x hx
    dsimp only [protocolDrift]
    rw [hm]
    exact (CompanionFoundations.drift_of_source_matching _ _ _ _ _ _
      (he a z x hx) (hk a z x hx)).symm
  exact hp E E' floor floor' hn
    (native_coefficient_transport E' hn' hb (fun a z x hx ↦ (hΓ a z x hx).symm)) h0

end
end MindFormal.A876FoundationsRepair
