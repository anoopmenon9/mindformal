import MindFormal.Example.A640ImaginedGoal.Experiments
import MindFormal.Run.A640ImaginedGoal.Access
import MindTag
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal

/-- 19.68.1; L644. P: one complete original Brownian ground with its usual
right-continuous filtration and measurable null sets; a positive failure budget.
H: no preparation, successful event, path enclosure or native winner is supplied.
C: the MS5.3 pair differs only in pulse strength 1/3. The prepared goal has zero
physical input throughout, starts unaware, reaches awareness with a strict
margin, wins IV at h, remains aware through 2h and wins an actual return there.
The actual initial output changes primary delivery on both value elements;
there are no later acts before the horizon. Both II writers, all III coordinates,
the nonconstant gain and D4 run in the original full-state equation. F1 pays
all 21 coordinates and all 18 scalar innovations of both minds, with strictly
positive noise chosen for the requested probability. General complete support
and logarithmic access tests are positive_support_iff and access_by_deadline;
the native construction derives its actual complete targets and IV margins.
No perceptual equivalence, zero-preparation invention or indefinite holding
is asserted. -/
@[clause "19.68" 1]
theorem result_19_68_1_L644 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {p : ℝ} (hp : 0 < p) :
    ∃ P : SourcePair true hB, ∃ good : Set Ω,
      MeasurableSet good ∧ 1 - p ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ R : (k : Fin 2) →
          SharpRealization (complete (P.regulator k)) () ω,
        P.FullEvent ω R ∧ ∀ k, AccessOutcome (P.regulator k) P.horizon ω (R k) :=
  source_access hB hnull hp

end
end MindFormal.A640ImaginedGoal
