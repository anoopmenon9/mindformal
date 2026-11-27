import MindFormal.Example.CompanionNoisePilot.ContinuingAwareness
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 04.15.3. In every nonexplosive complete native mind, a constant
nonzero original activity loading and the minimal zero-only floor imply
awareness above every finite bar at arbitrarily late times almost surely.
Even eventual permanent exclusion has measure zero. The original full
writers, causal world and both native records remain in CompleteExperiment;
no independence of complete histories, moment or ergodic premise is added. -/
@[clause "04.15" 3]
theorem result_04_15_3
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (α : ℝ) :
    (∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0, s ≤ t ∧
      α < GivenCompleteHistory.activity E.observed a t ω i) ∧
    μ {ω | ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t →
      GivenCompleteHistory.activity E.observed a t ω i ≤ α} = 0 :=
  continuing_awareness_no_exclusion E a i L hL hloading hlo hup α

end
end MindFormal.CompanionNoisePilot
