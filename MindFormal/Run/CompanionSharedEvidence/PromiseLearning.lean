import MindFormal.Run.CompanionFoundations.Writers
import MindFormal.Run.A641Awareness.ValueCredit
import MindFormal.Tools.CompanionSharedEvidence.PromiseAlgebra

set_option linter.style.header false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Reputation is a receiver-indexed vector on its encountered name content.
The code is not identified with a word, trust act, or transferable score. -/
def reputation (a : A) (name : Fin (N a)) (ω : Ω) (t : ℝ≥0) : Fin (n a) → V a → ℝ :=
  mindValue (E.observed.path a t ω) name

/-- MC2.1 on every actual finite horizon. All coordinates, both clocks, causal
returns and learning during the probe remain inside the complete experiment. -/
theorem promise_history (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ, H ≤ (E.equations.window k).time ω ∧
      ∀ a (name : Fin (N a)) (b : Fin (n a)) (τ : V a),
      reputation E a name ω H b τ - reputation E a name ω 0 b τ =
        (E.observed.member a).η b *
          (∫ t in (0 : ℝ)..(H : ℝ), A641Awareness.valueResponse E a ω name b τ t) +
        innovation E k a (.inr (.inr (.inl (name,b,τ)))) ω H := by
  let _ := Fintype.ofFinite J
  filter_upwards [CompanionFoundations.native_increment E floor, E.equations.coverage]
    with ω he hc H
  obtain ⟨k, hk⟩ := hc H
  refine ⟨k, hk, ?_⟩
  intro a name b τ
  have hh := he k a H hk (.inr (.inr (.inl (name,b,τ)))) (by intro i h; cases h)
  have hd (t : ℝ) : writer E a ω t.toNNReal (.inr (.inr (.inl (name,b,τ)))) =
      (E.observed.member a).η b * A641Awareness.valueResponse E a ω name b τ t := by
    dsimp only [writer, A641Awareness.valueResponse, assembledDrift,
      Sum.elim, EquationInstance.drift]
    ring
  simp_rw [hd] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh

/-- Two actual histories retain both full III integrands and both original
innovations; an instantaneous matched comparison is not substituted. -/
theorem promise_history_difference (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k l : ℕ, ∀ a (H : ℝ≥0),
      H ≤ (E.equations.window k).time ω → H ≤ (F.equations.window l).time ω →
      ∀ (name : Fin (N a)) (b : Fin (n a)) (τ : V a),
      reputation E a name ω H b τ - reputation F a name ω H b τ =
        (reputation E a name ω 0 b τ - reputation F a name ω 0 b τ) +
        (∫ t in (0 : ℝ)..(H : ℝ),
          writer E a ω t.toNNReal (.inr (.inr (.inl (name,b,τ)))) -
          writer F a ω t.toNNReal (.inr (.inr (.inl (name,b,τ))))) +
        (innovation E k a (.inr (.inr (.inl (name,b,τ)))) ω H -
          innovation F l a (.inr (.inr (.inl (name,b,τ)))) ω H) := by
  let _ := Fintype.ofFinite J
  filter_upwards [CompanionFoundations.native_write_difference E F floorE floorF]
    with ω hh k l a H he hf name b τ
  exact hh k l a H he hf _ (by intro i h; cases h)

end

section Coefficients
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- MC2.2: only the primary delivery changes at a matched complete state.
The baseline residual still includes every presence velocity and value. -/
theorem matched_delivery (d : MindDriftData C n T Λ) (u₀ u₁ q₀ q₁ : C → ℝ)
    (s : MindState C n T Λ) (name : C) (b : Fin n) (τ : T) :
    assembledDrift d u₁ q₁ s (.inr (.inr (.inl (name,b,τ)))) -
      assembledDrift d u₀ q₀ s (.inr (.inr (.inl (name,b,τ)))) =
    d.η b * d.presence (mindTrace s name) *
      (d.response (fun c ↦ assembledResidual d u₀ s τ c +
        (d.reward u₁ c - d.reward u₀ c)) b - d.response (assembledResidual d u₀ s τ) b) := by
  rw [CompanionFoundations.source_value_difference]
  ring

/-- The drift sign follows the response bracket; no elementwise promise
improvement is assumed from a nonnegative input or delivery. -/
theorem matched_delivery_nonnegative (d : MindDriftData C n T Λ)
    (u₀ u₁ q₀ q₁ : C → ℝ) (s : MindState C n T Λ) (name : C) (b : Fin n) (τ : T)
    (hη : 0 < d.η b) (hC : 0 < d.presence (mindTrace s name)) :
    (0 ≤ assembledDrift d u₁ q₁ s (.inr (.inr (.inl (name,b,τ)))) -
      assembledDrift d u₀ q₀ s (.inr (.inr (.inl (name,b,τ)))) ↔
      d.response (assembledResidual d u₀ s τ) b ≤
        d.response (fun c ↦ assembledResidual d u₀ s τ c +
          (d.reward u₁ c - d.reward u₀ c)) b) := by
  rw [matched_delivery]
  exact (delivery_sign _ _ _ _ hη hC).1

theorem residual_expansion (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (τ : T) (b : Fin n) :
    assembledResidual d u s τ b = d.reward u b +
      (∑ j, assembledPresenceRate d s j * mindValue s j b τ) -
      ∑ j, d.presence (mindTrace s j) / d.τ τ * mindValue s j b τ := by
  simp only [assembledResidual, sub_mul, Finset.sum_sub_distrib]
  ring

end Coefficients
end MindFormal.CompanionSharedEvidence
