import MindFormal.Run.A617Choice.Continuity
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

def TargetContinuityClaims : Prop :=
  (∀ (C : Type) [Fintype C] (σ χ g : ℝ), 0 < σ → 0 < χ →
    ∀ z : ℝ → C → ℝ, Continuous z → (∀ p i, 0 ≤ z p i) → ∀ i,
      Continuous (fun p ↦ normalizedTarget σ g (z p) i / χ)) ∧
  (∀ (C : Type) [Fintype C] (σ χ g L p q : ℝ), 0 < σ → 0 < χ →
    ∀ z : ℝ → C → ℝ, (∀ r i, 0 ≤ z r i) →
      (∀ i, |z p i - z q i| ≤ L * |p - q|) → ∀ i,
      |normalizedTarget σ g (z p) i / χ - normalizedTarget σ g (z q) i / χ| ≤
        Fintype.card C * L * |p - q| / (χ * σ))

theorem target_continuity_claims : TargetContinuityClaims :=
  ⟨fun _ _ _ _ _ hσ hχ z hz hn i ↦ target_read_continuous hσ hχ _ z hz hn i,
    fun _ _ _ _ _ _ _ _ hσ hχ z hn hz i ↦ target_read_bound hσ hχ z hn hz i⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.23.6: continuous full supports, a positive pool floor and fixed
positive unit give continuous target reads with the stated N L/(chi sigma)
maximum-norm bound. DW3.3 is on two original complete native paths, using
their actual full writers, normal pushes and common original innovations.
NativeContinuityData pays the integrated input/pulse/event/return bill and
uses the local state Lipschitz hold only before its stated stop. No event
calendar continuity is inferred from C1. Every state coordinate, hence
every D4 trace, and any calibrated Lipschitz read inherits the bound.
The final first-contact implication closes a cap from estimates valid
through that contact; it assumes no successful corridor. State-dependent
innovation differences require their separately paid coupling estimate.
A discontinuous endpoint therefore cannot arise while these common
regime, event and read conditions and vanishing bills are maintained. -/
@[clause "16.23" 6]
theorem result_16_23_6_L621
    (E₀ E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (D : NativeContinuityData E₀ E₁ a H) :
    TargetContinuityClaims ∧
    (∀ᵐ ω ∂μ, ω ∈ D.stream → ∀ t : ℝ≥0, t ≤ H → t ≤ D.stop ω →
      let bound := 2 * (D.initialError + D.JH) * Real.exp (2 * D.L * (H : ℝ))
      ‖E₀.observed.path a t ω - E₁.observed.path a t ω‖ ≤ bound ∧
      (∀ c, |E₀.observed.path a t ω c - E₁.observed.path a t ω c| ≤ bound) ∧
      ∀ (S : Set (MindState (Fin (N a)) (n a) (V a) (Λ a))) (K : ℝ≥0)
        (read : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ),
        LipschitzOnWith K read S → E₀.observed.path a t ω ∈ S →
        E₁.observed.path a t ω ∈ S →
        |read (E₀.observed.path a t ω) - read (E₁.observed.path a t ω)| ≤ K * bound) ∧
    (∀ (ω : Ω) (δ : ℝ),
      let x := CountableContinuationRepair.onHorizon (H := H)
        (CountableContinuationRepair.nativePath E₀ a ω)
      let y := CountableContinuationRepair.onHorizon (H := H)
        (CountableContinuationRepair.nativePath E₁ a ω)
      ‖x ⟨0, le_rfl, H.coe_nonneg⟩ - y ⟨0, le_rfl, H.coe_nonneg⟩‖ < δ →
      (∀ T : HorizonTime H, (∀ t, t ≤ T → ‖x t - y t‖ ≤ δ) → ‖x T - y T‖ < δ) →
      ∀ t, ‖x t - y t‖ < δ) := by
  refine ⟨target_continuity_claims, ?_, ?_⟩
  · filter_upwards [native_continuity E₀ E₁ a H D] with ω hω hs t ht hstop
    have hb := hω hs t ht hstop
    refine ⟨hb, fun c ↦ ?_, ?_⟩
    · exact (norm_le_pi_norm (E₀.observed.path a t ω - E₁.observed.path a t ω) c).trans hb
    · intro S K read hr hx hy
      have hh := hr.dist_le_mul _ hx _ hy
      rw [Real.dist_eq, dist_eq_norm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hb K.coe_nonneg)
  · intro ω δ x y hs hp
    exact ReceiptTiming.close_first_exit H.coe_nonneg x y hs hp

end
end MindFormal.A617Choice
