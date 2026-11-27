import MindFormal.Run.A695GamesRoles.ValueReads
import MindFormal.Tools.A695GamesRoles.Welfare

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

omit [Finite J] in
theorem native_read_positive (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H t : ℝ≥0) (ht : t ≤ H) (ω : Ω) {Δ drift allowance : ℝ}
    (gap : drift + allowance < Δ) (start : Δ ≤ read E a b 0 ω)
    (adverse : -drift ≤ finitePart E a b H t ω)
    (noise : |innovation E a b t ω| ≤ allowance) : 0 < read E a b t ω := by
  have he := accounting E a b H ω ht
  have hn := (abs_le.mp noise).1
  linarith

set_option maxHeartbeats 800000 in
-- The finite joint-battery certificate expands the complete native row family.
/-- All comparisons use one common full cap and original rows. Native
race/route/calibration exceptions belong to that cap, or are unioned once
in `failure`; no independence is required. -/
theorem native_comparison_survival {K : Type*} [Fintype K]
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
      stoppedBracket E (member k) (b k) H τ ω ≤ ENNReal.ofReal (variance k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (failure + ∑ k, rowPrice (allowance k) (variance k)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, ∀ t ≤ H,
        0 < read E (member k) (b k) (stopTime (τ ω) t) ω := by
  obtain ⟨good, hgm, hge, hp, hn⟩ := finite_stopped_battery E member b H τ hτ
    allowance variance hv ha enclosure hm mass
  refine ⟨good, hgm, hge, hp, fun ω hω k t ht ↦ ?_⟩
  exact native_read_positive E _ _ H _ ((stopTime_le _ _).trans ht) ω (gap k)
    (start ω (hge hω) k) (adverse ω (hge hω) k t ht)
    (le_of_lt (hn ω hω k (energy ω (hge hω) k) t ht))

set_option maxHeartbeats 800000 in
-- The finite joint-battery certificate expands the complete native row family.
/-- PM3.3 and PM3.4 preserve one specified judging certificate on its
whole domain. Exact ties/uniform domain implications are part of the
supplied calibration; signs are derived on the native joint event. -/
theorem native_prospective_welfare {K Trader Good : Type*}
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
