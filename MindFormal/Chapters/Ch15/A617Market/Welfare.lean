import MindTag
import MindFormal.Run.A617Market.LinearRead

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration Filter
open CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 18.29.2, L618. P: an admitted complete interacting continuation on its finite original Brownian ground and any fixed linear combination of its vector-value reads, for any person, good, finite horizon and stopping time. H: every coordinate with a nonzero read coefficient has no physical lower or upper boundary, as in W1.1's signed value class; the supplied complete experiment carries its actual native equations and causal returns. C: W1.2's exact change is the integral of the complete received writer plus the original innovation, and the innovation's actual quadratic partition sums converge in measure to the combined original-source bracket. All horizons, kinds, cross-coordinate and common-source terms remain. No innovation expectation, independent-person assumption, affine closure or finite-menu replacement is used. -/
@[clause "18.29" 2]
theorem result_18_29_2_L618 (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (hl : ∀ c, b c ≠ 0 → (E.normal.range a).lower c = none)
    (hu : ∀ c, b c ≠ 0 → (E.normal.range a).upper c = none)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    (∀ᵐ ω ∂μ, ∀ t ≤ H,
      read E a b t ω-read E a b 0 ω=
        (∑ c, b c * (∫ s in Ioc 0 t, writer E a s ω c ∂timeMeasure))+
          innovation E a b t ω) ∧
      TendstoInMeasure μ (BrownianFiltration.quadraticSum (stoppedInnovation E a b τ) H)
        atTop (fun ω ↦ (stoppedBracket E a b H τ ω).toReal) :=
  ⟨complete_linear_change E a b hl hu H,stopped_bracket E a b H τ hτ⟩

omit [Countable J] in
/-- 18.29.3, L618. P: the same complete received continuation, a person and fixed whole-good linear read coefficients, an owned good, original positive commodity prices, a judging time and realized path. H: the owned good's actual endpoint coefficient is nonnegative (the printed positive-weight class implies this). C: the original owned unit maximizes over every nonnegative bundle affordable with its entire original price budget if and only if every complete W1.3 comparison is nonnegative. The coefficients are reads of this actual continuation. The reverse direction tests the affordable fractional unit p_i/p_j; no sampled menu, new wealth, or independently frozen endpoint ranking is substituted. -/
@[clause "18.29" 3]
theorem result_18_29_3_L618 {C : Type*} [Fintype C]
    (a : A) (coeff : C → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (i : C) (price : C → ℝ) (hp : ∀ j, 0 < price j) (H : ℝ≥0) (ω : Ω)
    (hown : 0 ≤ read E a (coeff i) H ω) :
    wholeBudgetMaximum (fun j ↦ read E a (coeff j) H ω) price i ↔
      ∀ j, 0 ≤ read E a (coeff i) H ω-(price i/price j) * read E a (coeff j) H ω :=
  wholeBudget_iff _ price i hp hown

omit [Countable J] in
/-- 18.29.4, L618. P: complete endpoint judgments on the declared quantity-linear whole-bundle domain, with each commodity weight read from its owner's actual received continuation. H: a feasible permutation cycle is strictly preferred by every owner at this endpoint. C: that cycle is a strict Pareto improvement on the old assignment, and no resource-price certificate can support the old assignment under these same endpoint judgments. The proof adds resource costs rather than interpersonal values and keeps all nonnegative bundles in the domain. Initial support or a changed judging profile supplies no endpoint efficiency premise. -/
@[clause "18.29" 4]
theorem result_18_29_4_L618 {C : Type*} [Fintype C] [Nonempty C]
    (owner : C → A)
    (coeff : (i : C) → C → CoordinateIndex (Fin (N (owner i)))
      (n (owner i)) (V (owner i)) (Λ (owner i)) → ℝ)
    (H : ℝ≥0) (ω : Ω) (σ : Equiv.Perm C)
    (h : ∀ i, read E (owner i) (coeff i i) H ω <
      read E (owner i) (coeff i (σ i)) H ω) :
    let w := fun i j ↦ read E (owner i) (coeff i j) H ω
    MarketComparisonMath.ParetoImprovement (fun _ ↦ nonnegativeBundles)
      (fun i ↦ unitBundle i) (fun i ↦ linearOrder (w i))
        (permutationAllocation (Equiv.refl C)) (permutationAllocation σ) ∧
    (∀ p : MarketComparisonMath.ResourcePrices C,
      ¬MarketComparisonMath.PriceCertificate (fun _ ↦ nonnegativeBundles)
        (fun i ↦ unitBundle i) p (fun i ↦ linearOrder (w i))
          (permutationAllocation (Equiv.refl C))) :=
  cycle_excludes_prices _ σ h

end
end MindFormal.A617Market
