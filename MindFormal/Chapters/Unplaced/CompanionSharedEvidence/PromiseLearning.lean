import MindFormal.Run.CompanionSharedEvidence.PromiseLearning
import MindTag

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

/-- MC2.1--2, with every part moving: the receiver's encountered name has its
own traced full-forecast III history, at each separate value rate, plus its
original innovation on an actual covering window. Matched current-state
delivery changes exactly the response bracket, whose sign is decisive for
positive presence/rate. Uniform nonnegative delivery effects are equivalent
to monotonicity of each response output; the equations do not impose it.
Two actual continuations pay both full history integrands and innovations.
The finite signed history and two-endpoint comparison bills are included.
No native probe, trust act or subsequent history ordering is assumed from an
instantaneous increment. Supplied proof steps: none. -/
@[clause "21.12" 1]
theorem result_21_12_1 (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    (∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ, H ≤ (E.equations.window k).time ω ∧
      ∀ a (name : Fin (N a)) (b : Fin (n a)) (τ : V a),
      reputation E a name ω H b τ - reputation E a name ω 0 b τ =
        (E.observed.member a).η b *
          (∫ t in (0 : ℝ)..(H : ℝ), A641Awareness.valueResponse E a ω name b τ t) +
        innovation E k a (.inr (.inr (.inl (name,b,τ)))) ω H) ∧
    (∀ a (u₀ u₁ q₀ q₁ : Fin (N a) → ℝ)
      (s : MindState (Fin (N a)) (n a) (V a) (Λ a)) name b τ,
      assembledDrift (E.observed.member a).drift u₁ q₁ s (.inr (.inr (.inl (name,b,τ)))) -
        assembledDrift (E.observed.member a).drift u₀ q₀ s (.inr (.inr (.inl (name,b,τ)))) =
      (E.observed.member a).η b * (E.observed.member a).presence (mindTrace s name) *
        ((E.observed.member a).response (fun c ↦
          assembledResidual (E.observed.member a).drift u₀ s τ c +
          ((E.observed.member a).drift.reward u₁ c -
            (E.observed.member a).drift.reward u₀ c)) b -
          (E.observed.member a).response
            (assembledResidual (E.observed.member a).drift u₀ s τ) b)) ∧
    (∀ a (u₀ u₁ q₀ q₁ : Fin (N a) → ℝ)
      (s : MindState (Fin (N a)) (n a) (V a) (Λ a)) name b τ,
      0 < (E.observed.member a).η b →
      0 < (E.observed.member a).presence (mindTrace s name) →
      (0 ≤ assembledDrift (E.observed.member a).drift u₁ q₁ s (.inr (.inr (.inl (name,b,τ)))) -
        assembledDrift (E.observed.member a).drift u₀ q₀ s (.inr (.inr (.inl (name,b,τ)))) ↔
        (E.observed.member a).response (assembledResidual (E.observed.member a).drift u₀ s τ) b ≤
          (E.observed.member a).response (fun c ↦
            assembledResidual (E.observed.member a).drift u₀ s τ c +
            ((E.observed.member a).drift.reward u₁ c -
              (E.observed.member a).drift.reward u₀ c)) b)) ∧
    (∀ a b, (∀ x h : Fin (n a) → ℝ, (∀ i, 0 ≤ h i) →
      (E.observed.member a).response x b ≤ (E.observed.member a).response (x+h) b) ↔
      Monotone (fun x ↦ (E.observed.member a).response x b)) ∧
    (∀ᵐ ω ∂μ, ∀ k l : ℕ, ∀ a (H : ℝ≥0),
      H ≤ (E.equations.window k).time ω → H ≤ (F.equations.window l).time ω →
      ∀ (name : Fin (N a)) (b : Fin (n a)) (τ : V a),
      reputation E a name ω H b τ - reputation F a name ω H b τ =
        (reputation E a name ω 0 b τ - reputation F a name ω 0 b τ) +
        (∫ t in (0 : ℝ)..(H : ℝ),
          writer E a ω t.toNNReal (.inr (.inr (.inl (name,b,τ)))) -
          writer F a ω t.toNNReal (.inr (.inr (.inl (name,b,τ))))) +
        (innovation E k a (.inr (.inr (.inl (name,b,τ)))) ω H -
          innovation F l a (.inr (.inr (.inl (name,b,τ)))) ω H)) ∧
    (∀ v₀ v₁ d ξ dstar noise : ℝ, v₁-v₀ = d+ξ → dstar ≤ d →
      |ξ| ≤ noise → noise < dstar → v₀ < v₁) ∧
    (∀ a b a₀ b₀ e₀ e₁ : ℝ, |a-a₀| ≤ e₀ → |b-b₀| ≤ e₁ →
      |(b-a)-(b₀-a₀)| ≤ e₀+e₁) := by
  refine ⟨promise_history E floorE, ?_, ?_, ?_, promise_history_difference E F floorE floorF,
    ?_, endpoint_increment_error⟩
  · intro a u₀ u₁ q₀ q₁ s name b τ
    exact matched_delivery _ _ _ _ _ _ _ _ _
  · intro a u₀ u₁ q₀ q₁ s name b τ hη hC
    exact matched_delivery_nonnegative _ _ _ _ _ _ _ _ _ hη hC
  · intro a b
    exact delivery_monotone_iff _
  · intro v₀ v₁ d ξ dstar noise hh hl hi hc
    exact signed_history_margin hh hl hi hc

/-- Reputation is precisely the receiver's own vector value on its encountered
promiser-name content, at every horizon and time, and it obeys the full signed
native III history. The name is a supplied acquired code; no shared word,
transferable stock or acquired report/trust route is inferred from this
definition. Supplied proof steps: none. -/
@[clause "21.12" 2]
theorem result_21_12_2 (floor : A674GeneralNoise.FloorOnly E) :
    (∀ a name ω t, reputation E a name ω t = mindValue (E.observed.path a t ω) name) ∧
    (∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ, H ≤ (E.equations.window k).time ω ∧
      ∀ a (name : Fin (N a)) (b : Fin (n a)) (τ : V a),
      reputation E a name ω H b τ - reputation E a name ω 0 b τ =
        (E.observed.member a).η b *
          (∫ t in (0 : ℝ)..(H : ℝ), A641Awareness.valueResponse E a ω name b τ t) +
        innovation E k a (.inr (.inr (.inl (name,b,τ)))) ω H) :=
  ⟨fun _ _ _ _ ↦ rfl, promise_history E floor⟩

end
end MindFormal.CompanionSharedEvidence
