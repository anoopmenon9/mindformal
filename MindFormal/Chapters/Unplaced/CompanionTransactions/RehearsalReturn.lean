import MindFormal.Example.CompanionTransactions.RehearsalReturn
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
open A678PracticeCounters

/-- 18.5.2. The fixed admitted practice member has a complete native
rehearsal continuation on an original-noise event of probability at least
1-10^-6. Its native IV selects content zero, its actual V records cause
strict-past feedback, and its acquired support and later primary return
change while its sensed and primary sets stay exactly the same. Brownian
ground and completion are premises; neither the run nor the event is given. -/
@[clause "18.5" 2]
theorem result_18_5_2 {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ (r : Native 2 hB) (L : r.Regulator) (good : Set Ω),
      MeasurableSet good ∧ 1 - 1/1000000 ≤ μ.real good ∧
      (∀ q : ℝ≥0, A674GeneralNoise.NativeBinding (complete L) (fun _ : Ω ↦ ())
        (history L q) (fun _ ↦ q) (fun _ ↦ ((5/2 : ℝ≥0) : WithTop ℝ≥0))
        (fun _ ↦ ()) true true) ∧
      (mind 2).sensed = Finset.univ ∧ (mind 2).primary = Finset.univ ∧
      ∀ ω ∈ good, Outcome L ω ∧
        ((actual L).nativeSearch (5/2) ω () true 0).event = some (0,0) ∧
        (mind 2).drift.reward ((actual L).input 0 ω ()) 0 = 1 ∧
        (mind 2).drift.reward ((actual L).input (1/2) ω ()) 0 = 1 + (small : ℝ) ∧
        (mind 2).drift.reward ((actual L).input 0 ω ()) 0 <
          (mind 2).drift.reward ((actual L).input (1/2) ω ()) 0 :=
  RehearsalReturn.exists_return_change hnull

end
end MindFormal.CompanionTransactions
