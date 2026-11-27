import MindTag
import MindFormal.Example.A630GameLearning.Arms

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Source
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000))
    {B : GroupSources→ℝ≥0→Ω→ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω,μ s=0 → MeasurableSet[ℱ 0] s)

include hnull

/-- 19.23.6; L632. P: both players of the constructed complete reminder
arm, all epsilon in (0,10^-7]. H: the declared stage game and common cost
one eighth, scored at the actual second marks completed by time one.
Supplied steps: none. C: expected gain from replacing one's recorded act
by L is at least (1-Q_epsilon)/4 for each player. deviationGain explicitly
assigns zero to missing or late/noncompletion records, uses all completed
opponent labels, and is nonnegative on every record. The certified actual
RR record has gain one quarter. This is a finite encounter deviation test;
no long-run or invariant conclusion and no noise centering is assumed. -/
@[clause "19.23" 6]
theorem result_19_23_6_L632 :
    ∃ A : Arms he hB,∀ a : Fin 2,
      (1-Q epsilon)/4≤∫ y,deviationGain y.1 a ∂(nextLaw he true A.reminderRegulator) := by
  obtain ⟨A⟩ := arms_exists he hB hnull
  exact ⟨A,A.regret⟩

end
end MindFormal.A630GameLearning
