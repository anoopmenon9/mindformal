import MindTag
import MindFormal.Run.A695GamesRoles.Prices
import MindFormal.Example.A695GamesRoles.StrictPrices

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeRoles A617Market MarketComparisonMath
open scoped NNReal BigOperators

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))

/-- Persistent dispersion uses the supplied invariant full occupation and
positive actual accepted mass, including supply and replenishment in the
retained instrument. Invariance or a world stationary law is not constructed. -/
@[clause "18.15" 3]
theorem result_18_15_3_L697 {K : ℕ} (π : Measure X) [IsProbabilityMeasure π]
    (occupation : p.transition E ∘ₘ π = π)
    (paid : OfferRecord A N n V Λ Unit → Option (Fin K)) (hp : Measurable paid)
    (grid : Fin K → ℝ)
    (positive : 0 < ∑ k, (priceMass E p π paid hp).mass (some k)) :
    p.transition E ∘ₘ π = π ∧
      (0 < priceVariance
        (acceptedProbability (fun k ↦ (priceMass E p π paid hp).mass (some k))) grid ↔
        ∃ i j, grid i < grid j ∧
          0 < (priceMass E p π paid hp).mass (some i) *
            (priceMass E p π paid hp).mass (some j)) :=
  stationary_dispersion E p π occupation paid hp grid positive

/-- The ergodic branch projects the same actual stationary encounter
shift to each accepted-price bin. Free/event may decode a declared finite
trade slot or count opportunity, with no-trade retained in the parent. -/
@[clause "18.15" 4]
theorem result_18_15_4_L697 {next : Ω → Ω} (ergodic : Ergodic next μ)
    (occupation : p.transition E ∘ₘ μ.map p.enter = μ.map p.enter)
    (free event : Set (OfferRecord A N n V Λ Unit))
    (hf : MeasurableSet free) (he : MeasurableSet event)
    (positive : 0 < (p.kernel E ∘ₘ μ.map p.enter).real free) :
    p.transition E ∘ₘ μ.map p.enter = μ.map p.enter ∧
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k ↦
      birkhoffAverage ℝ next (((actualRecord E p) ⁻¹' (free ∩ event)).indicator
        (1 : Ω → ℝ)) k ω /
      birkhoffAverage ℝ next (((actualRecord E p) ⁻¹' free).indicator
        (1 : Ω → ℝ)) k ω) Filter.atTop
      (nhds ((cond (p.kernel E ∘ₘ μ.map p.enter) free).real event)) :=
  ⟨occupation, accepted_histogram E p ergodic free event hf he positive⟩

/-- The strict-order corner eliminates dispersion exactly when its actual
acceptance leaves one numerical price. The equivalence permits many
displayed/refused prices and duplicate grid labels. -/
@[clause "18.15" 5]
theorem result_18_15_5_L697 {K : ℕ}
    (paid : OfferRecord A N n V Λ Unit → Option (Fin K)) (hp : Measurable paid)
    (grid : Fin K → ℝ)
    (positive : 0 < ∑ k, (priceMass E p (μ.map p.enter) paid hp).mass (some k)) :
    (priceVariance
      (acceptedProbability (fun k ↦ (priceMass E p (μ.map p.enter) paid hp).mass (some k)))
      grid = 0 ↔
      ∃ c : ℝ, ∀ k, 0 < (priceMass E p (μ.map p.enter) paid hp).mass (some k) →
        grid k = c) ∧
      (∀ i, 0 < strictPriceGrid i ∧ strictPriceGrid i < 4) ∧
      priceVariance (acceptedProbability (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
        strictPriceGrid = 1 :=
  ⟨variance_zero_iff_one_price _ _
    (fun _ ↦ (priceMass E p (μ.map p.enter) paid hp).nonnegative _) positive,
    strict_price_dispersion⟩

/-- Strict-order acceptance does not force the singleton condition above. -/
theorem strict_order_alone_permits_dispersion :
    (∀ i, 0 < strictPriceGrid i ∧ strictPriceGrid i < 4) ∧
      priceVariance (acceptedProbability (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
        strictPriceGrid = 1 := strict_price_dispersion

end
end MindFormal.A695GamesRoles
