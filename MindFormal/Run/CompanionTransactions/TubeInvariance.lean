import MindFormal.Run.CompanionTransactions.MarketInterface
import MindFormal.Run.A595Trade.CompleteIto

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RefusalRoutes
open A595Trade ItoFiltration
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H)

/-- The actual C² boundary formula. `windowFV` is the complete native
drift integral PLUS its normal regulator; the rows are the original rows.
Localization supplies the derivative bound instead of assuming the formula. -/
def NativeBoundaryIdentity (a : A)
    (F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (hF : ContDiff ℝ 2 F) (R : ℝ≥0) : Prop :=
  ∃ C : ℝ, ∃ hC : ∀ i t ω,
      |stateFirst F (stateLocalization (windowState E w a) R t ω) i| ≤ C,
    ∀ᵐ ω ∂μ, F (stateLocalization (windowState E w a) R H ω) -
      F (stateLocalization (windowState E w a) R 0 ω) =
      finiteStieltjes F (fun t => stateLocalization (windowState E w a) R t ω)
        (fun t i => localizedFiniteVariation (windowState E w a) R (windowFV E w a) i t ω) H +
      finiteStochasticTerm hB H hF
        (stateLocalization_predictable (windowState_adapted E w a)
          (windowState_continuous E w a) R) hC
        (fun i => stateLocalizedRow H (windowState E w a) (windowState_adapted E w a)
          (windowState_continuous E w a) R (w.rows a i)) ω +
      (1/2 : ℝ) * finiteCovarianceTerm F H
        (fun i => stateLocalizedRow H (windowState E w a) (windowState_adapted E w a)
          (windowState_continuous E w a) R (w.rows a i))
        (stateLocalization (windowState E w a) R) ω

theorem native_boundary_identity
    (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S) (a : A)
    (F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (hF : ContDiff ℝ 2 F) (R : ℝ≥0) : NativeBoundaryIdentity E w a F hF R :=
  complete_window_ito E w hnull a hF R

variable {Mark : Type*} [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  {X : Type*} [MeasurableSpace X]

/-- The tube may inspect ALL path, push, input and IV/V coordinates in
the round record. Its actual exit probability is the integral of its actual
conditional full-history exit kernel. No fixed-state Markov closure enters. -/
theorem native_tube_exit
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    {tube : Set (OfferRecord A N n V Λ Mark)} (ht : MeasurableSet tube) :
    μ ((next.record E.observed) ⁻¹' tubeᶜ) =
      ∫⁻ x, next.kernel E.observed c (first.context E.observed enter) x tubeᶜ
        ∂μ.map (first.context E.observed enter) := by
  have : IsMarkovKernel (next.kernel E.observed c (first.context E.observed enter)) :=
    next.kernel_probability E.observed c _
  rw [← Measure.map_apply (next.measurable_record E.observed) ht.compl,
    ← complete_next_law E first next c he,
    Measure.bind_apply ht.compl (Kernel.aemeasurable _)]

theorem native_tube_preservation
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    {tube : Set (OfferRecord A N n V Λ Mark)} (ht : MeasurableSet tube) :
    μ ((next.record E.observed) ⁻¹' tube) = 1 ↔
      (∀ᵐ x ∂μ.map (first.context E.observed enter),
        next.kernel E.observed c (first.context E.observed enter) x tubeᶜ = 0) := by
  rw [← prob_compl_eq_zero_iff (ht.preimage (next.measurable_record E.observed))]
  rw [show ((next.record E.observed) ⁻¹' tube)ᶜ =
    (next.record E.observed) ⁻¹' tubeᶜ from rfl,
    native_tube_exit E first next c he ht]
  exact lintegral_eq_zero_iff ((next.kernel E.observed c
    (first.context E.observed enter)).measurable_coe ht.compl)

end
end MindFormal.CompanionTransactions
