import MindFormal.Run.A595Carried.Certificate
import MindTag

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- 12.29.12, RC9.7. P: E is the complete actual native history on its
original finite Brownian ground; a,H identify the mind and complete run
window. C packages the printed verified full-writer reference, entering
error d0, row allowances, original row quadratic-variation bounds, local
full-state Lipschitz constant L, cumulative mode/input drift discrepancy,
its separately priced measurable stream event, and artificial clearance.
H: exactly those coefficient, start, integral-budget and clearance tests
in CorridorControl; neither a state corridor, successful native event nor
no-exit conclusion is supplied. Ordinary activity-floor reflection is a
permitted instance of the more general installed normal-path contract.
C: one measurable original-innovation event has mass at least 1-failure,
where error=2(d0+max allowance+mismatch)exp(2LH) and failure is the union
price min(1,stream failure+sum of original row exponential prices), with
zero-energy rows priced zero. On it the full native state remains in the
corridor with first exit excluded and all read margins hold. The clipped
recall sandwich uses maxima of that same full moving reference at alpha
plus/minus error. Every II term, vector III, gain, D4, native IV/V clock,
entering release and action-dependent input remains in E; no event or
writer is frozen. The result is a finite certificate at the stated
hypotheses, not an evaluated general recall curve. Steps: none. -/
@[clause "12.29" 12]
theorem result_12_29_12_L598 (C : CorridorControl E a H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
      1 - C.failure ≤ μ.real good ∧
      (∀ ω ∈ good, C.Tube ω ∧ ∀ α, C.Protected ω α) ∧
      ∀ i α,
        max 0 (μ.real (referenceRecall C i (α + C.error)) - C.failure) ≤
          μ.real (completeRecall E a H i α) ∧
        μ.real (completeRecall E a H i α) ≤
          min 1 (μ.real (referenceRecall C i (α - C.error)) + C.failure) := by
  obtain ⟨good, hm, he, hp, ht, hr⟩ := complete_certificate C
  refine ⟨good, hm, he, hp, ht, fun i α ↦ ?_⟩
  exact ⟨max_le measureReal_nonneg (hr i α).1,
    le_min (measureReal_le_one) (hr i α).2⟩

end
end MindFormal.A595Carried
