import MindTag
import MindFormal.Example.A630GameLearning.Arms

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

universe u
namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Source Page
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000))
    {B : GroupSources→ℝ≥0→Ω→ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω,μ s=0 → MeasurableSet[ℱ 0] s)

include hnull

/-- 19.23.2; L632. P: arbitrary latent measurable spaces, common entering
latent distributions, arbitrary randomized update/response kernels, common
parameters and any finite number of updates. H: those kernels read only
the full timed economic record, including both actual action histories,
the game and both payoff streams. Supplied steps: none. C: the constructed
native arms have that same record; induction through the update kernels
gives identical learner responses almost surely, while no common response
law can equal both actual complete next-record laws. This disproves the
specified universal record-only reduction over admitted minds; it makes
no claim against feature learners or treatment-dependent initial states. -/
@[clause "19.23" 2]
theorem result_19_23_2_L632 :
    ∃ A : Arms he hB,
      (∀ᵐ ω ∂μ,economicRecord A.reminderRegulator ω=commonRecord ∧
        economicRecord A.controlRegulator ω=commonRecord) ∧
      ∀ (X : Type u) [MeasurableSpace X] (initial : Measure X)
        (update : ℕ→EconomicRecord→Kernel X X)
        (response : EconomicRecord→Kernel X NextRecord) (n : ℕ),
        (∀ᵐ ω ∂μ,
          response (economicRecord A.reminderRegulator ω) ∘ₘ
              learnerState initial update (economicRecord A.reminderRegulator ω) n=
            response (economicRecord A.controlRegulator ω) ∘ₘ
              learnerState initial update (economicRecord A.controlRegulator ω) n) ∧
        ¬(response commonRecord ∘ₘ learnerState initial update commonRecord n=
            nextLaw he true A.reminderRegulator ∧
          response commonRecord ∘ₘ learnerState initial update commonRecord n=
            nextLaw he false A.controlRegulator) := by
  obtain ⟨A⟩ := arms_exists he hB hnull
  refine ⟨A,A.common_economics,?_⟩
  intro X _ initial update response n
  refine ⟨?_,A.no_record_reduction initial update response n⟩
  filter_upwards [A.common_economics] with ω hh
  exact record_only_response initial update response (hh.1.trans hh.2.symm) n

/-- 19.23.5; L632. P: every probability-valued predictor of the complete
common economic record, with arbitrary parameters or randomized latent
computation. H: the printed original Brownian ground conditions and fixed
epsilon family only. Supplied steps: none. C: complete native arms exist,
their record-based predictions are identical almost surely, and their
worst-arm TV error on the actual timed next marks AND stage payoffs is at
least 1/2-Q_epsilon. The separating event and both probability bounds are
derived from the native witness, not supplied to an abstract TV lemma. -/
@[clause "19.23" 5]
theorem result_19_23_5_L632 :
    ∃ A : Arms he hB,∀ (prediction : EconomicRecord→Measure NextRecord)
      [∀ h,IsProbabilityMeasure (prediction h)],
      (∀ᵐ ω ∂μ,prediction (economicRecord A.reminderRegulator ω)=
        prediction (economicRecord A.controlRegulator ω)) ∧
      1/2-Q epsilon ≤ max
        (totalVariation (nextLaw he true A.reminderRegulator) (prediction commonRecord))
        (totalVariation (nextLaw he false A.controlRegulator) (prediction commonRecord)) := by
  obtain ⟨A⟩ := arms_exists he hB hnull
  exact ⟨A,fun prediction _ ↦ A.record_predictor prediction⟩

end
end MindFormal.A630GameLearning
