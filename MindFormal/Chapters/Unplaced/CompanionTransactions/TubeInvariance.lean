import MindFormal.Run.CompanionTransactions.TubeInvariance
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RefusalRoutes
open scoped NNReal
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {Mark : Type*} [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  {X : Type*} [MeasurableSpace X]

/-- 18.4.1. A safe set of COMPLETE round records can inspect the whole
continuous path, input, native floor and IV/V histories. Unit preservation
is equivalent to zero conditional exit mass on reached complete histories;
an accessible positive exit refutes it. The boundary formula is derived
for every localized smooth read and retains native drift, original loading,
quadratic variation and the activity floor, including through switches. -/
@[clause "18.4" 1]
theorem result_18_4_1
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S)
    {H : ℝ≥0} (w : E.observed.EquationWindow hB H)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    {tube : Set (OfferRecord A N n V Λ Mark)} (ht : MeasurableSet tube) :
    (μ ((next.record E.observed) ⁻¹' tube) = 1 ↔
      (∀ᵐ x ∂μ.map (first.context E.observed enter),
        next.kernel E.observed c (first.context E.observed enter) x tubeᶜ = 0)) ∧
    (0 < μ ((next.record E.observed) ⁻¹' tubeᶜ) →
      μ ((next.record E.observed) ⁻¹' tube) ≠ 1) ∧
    (∀ (a : A) (F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
      (hF : ContDiff ℝ 2 F) (R : ℝ≥0), NativeBoundaryIdentity E w a F hF R) := by
  refine ⟨native_tube_preservation (.complete E) first next c he ht, ?_, ?_⟩
  · intro hexit hinv
    have hz := (prob_compl_eq_zero_iff
      (ht.preimage (next.measurable_record E.observed))).mpr hinv
    exact (ne_of_gt hexit) hz
  · intro a F hF R
    exact native_boundary_identity E w hnull a F hF R

end
end MindFormal.CompanionTransactions
