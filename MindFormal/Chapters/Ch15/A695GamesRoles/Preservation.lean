import MindTag
import MindFormal.Run.A695GamesRoles.Survival

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection
open CountableScopeRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

set_option maxHeartbeats 800000 in
-- The finite joint-battery certificate expands the complete native row family.

/-- L697 whole-domain prospective certificate: all native comparisons share one original-row cap, with separate resource-cost allowances. -/
@[clause "18.13" 3]
theorem result_18_13_3_L697 {K Trader Good : Type*}
    [Fintype K] [Fintype Trader] [Fintype Good]
    (member : K → A)
    (b : (k : K) → CoordinateIndex (Fin (N (member k))) (n (member k))
      (V (member k)) (Λ (member k)) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (Δ drift allowance variance : K → ℝ)
    (ha : ∀ k, 0 < allowance k) (hv : ∀ k, 0 ≤ variance k)
    (gap : ∀ k, drift k + allowance k < Δ k)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {failure : ℝ}
    (mass : 1 - failure ≤ μ.real enclosure)
    (start : ∀ ω ∈ enclosure, ∀ k, Δ k ≤ read E (member k) (b k) 0 ω)
    (adverse : ∀ ω ∈ enclosure, ∀ k, ∀ t ≤ H,
      -drift k ≤ finitePart E (member k) (b k) H (stopTime (τ ω) t) ω)
    (energy : ∀ ω ∈ enclosure, ∀ k,
      stoppedBracket E (member k) (b k) H τ ω ≤ ENNReal.ofReal (variance k))
    (domain : Trader → Set (Good → ℝ)) (endowment : Trader → Good → ℝ)
    (quote : MarketComparisonMath.ResourcePrices Good)
    (order : Trader → MarketComparisonMath.JudgingOrder (Good → ℝ))
    (candidate : MarketComparisonMath.ResourceAllocation domain endowment)
    (calibration : ∀ ω ∈ enclosure,
      (∀ k, ∀ t ≤ H, 0 < read E (member k) (b k) (stopTime (τ ω) t) ω) →
        MarketComparisonMath.PriceCertificate domain endowment quote order candidate) :
    (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (failure + ∑ k, rowPrice (allowance k) (variance k)) ≤ μ.real good ∧
      (∀ ω ∈ good, ∀ k, ∀ t ≤ H,
        0 < read E (member k) (b k) (stopTime (τ ω) t) ω) ∧
      (good.Nonempty → ¬ ∃ alternative : MarketComparisonMath.ResourceAllocation domain endowment,
        MarketComparisonMath.ParetoImprovement domain endowment order candidate alternative)) ∧
    (∀ (alternative : MarketComparisonMath.ResourceAllocation domain endowment)
      (deficit : Trader → ℝ) (j : Trader) (surplus : ℝ),
      (∑ l, deficit l) < surplus →
      (∀ l, (if l = j then surplus else 0) - deficit l ≤
        MarketComparisonMath.resourceCost quote (alternative.bundle l) -
          MarketComparisonMath.resourceCost quote (endowment l)) → False) := by
  classical
  obtain ⟨good, hgm, hge, hp, hsign⟩ := native_comparison_survival E member b H τ hτ
    Δ drift allowance variance ha hv gap enclosure hm mass start adverse energy
  refine ⟨⟨good, hgm, hge, hp, hsign, ?_⟩, ?_⟩
  · rintro ⟨ω,hω⟩
    exact MarketComparisonMath.price_excludes_pareto domain endowment quote order candidate
      (calibration ω (hge hω) (hsign ω hω))
  · intro alternative deficit j surplus strict costs
    exact strict_resource_surplus domain endowment quote alternative deficit j surplus strict costs


end
end MindFormal.A695GamesRoles
