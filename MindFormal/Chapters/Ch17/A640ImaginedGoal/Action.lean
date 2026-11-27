import MindFormal.Example.A640ImaginedGoal.Experiments
import MindTag
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal

/-- 19.68.5; L644. P: one complete original Brownian ground with its usual
right-continuous filtration and measurable null sets; any positive failure
budget. H: no successful run, selected mark, invariant or probability bound.
C: the exact MS5.4 prepared pair changes only pulse strength 1 to 3. Native
IV selects the unpresented goal at zero. The weak mind's first useful act
falls in (h/3,2h/3); the strong mind's entire V record is empty through h,
although its goal is brighter throughout the claimed pre-act window and
the helpful relation remains positive. The world actually changes primary
input after that weak act and the continuation is included. The complete
pools, both II writers, both value derivatives (including the -3/800 read
term), moving gain and D4 are retained. F1 pays both full 21-coordinate
states and all 18 positive scalar innovations per mind for probability at
least 1-p. No unchanged-input comparison after the act, fixed-noise
infinite-time superiority or universally harmful attention is asserted. -/
@[clause "19.68" 5]
theorem result_19_68_5_L644 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {p : ℝ} (hp : 0 < p) :
    ∃ P : SourcePair false hB, ∃ good : Set Ω,
      MeasurableSet good ∧ 1 - p ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ R : (k : Fin 2) →
          SharpRealization (complete (P.regulator k)) () ω,
        P.FullEvent ω R ∧ ActionOutcome P.native P.regulator P.horizon ω R :=
  source_action hB hnull hp

end
end MindFormal.A640ImaginedGoal
