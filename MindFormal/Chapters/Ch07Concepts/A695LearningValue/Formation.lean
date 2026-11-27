import MindFormal.Example.A695LearningValue.FormationCount
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal ENat
variable {Ω : Type*} [MeasurableSpace Ω]

/-- P: 10.17.3 / CC9 part 2. H: the original finite independent Brownian
basis and its completed filtration. C: one fixed admitted, fully active
four-content instance has the same full received stream, recurrent joint
primary pulses and native focus/action records on positive sets that pass
and fail every prescribed finite formation cutoff. The candidate starts
nonsensed and blank. All five full-pool forward/singleton/return reads are
actual I--V observables; both value elements and actual gain change on both
sets. Every W/x/v row has independent positive unit loading. The controls
subtract the complete original I--III drifts, integrate D4 and have finite
energy; joint translated Brownian support and full reflected native-path
comparison derive the events and both records. No tube outcome, calibration,
acquired bank, winner or formation conclusion is a supplied hypothesis.
The ground and instance are fixed before quantifying over all finite K. -/
@[clause "10.17" 3]
theorem result_10_17_3_L698 (G : EquationGround Ω Formation.Sources)
    (hG : CompletedEquationGround G) :
    (∀ i, mindRelation Formation.startState 2 i = 0 ∧
      mindRelation Formation.startState i 2 = 0) ∧
    mindActivity Formation.startState 2 = 0 ∧
    mindTrace Formation.startState 2 () = 0 ∧
    2 ∉ Formation.mind.sensed ∧
    (∀ m, Formation.input (Formation.recurrence m) 0 = 1/10 ∧
      Formation.input (Formation.recurrence m) 1 = 1/10) ∧
    (∀ K : ℕ, MeasurableSet {ω | Formation.formationCount (Formation.global G hG ω) ≤ K}) ∧
    (∀ K : ℕ, 1 ≤ K →
      0 < G.μ {ω | Formation.formationCount (Formation.global G hG ω) ≤ K} ∧
      0 < G.μ {ω | K < Formation.formationCount (Formation.global G hG ω)} ∧
      ∃ pass fail : Set Ω,
        MeasurableSet pass ∧ MeasurableSet fail ∧
        0 < G.μ pass ∧ 0 < G.μ fail ∧
        (∀ ω ∈ pass, Formation.live (Formation.global G hG ω) ∧
          Formation.formedBy (Formation.global G hG ω) K) ∧
        (∀ ω ∈ fail, Formation.live (Formation.global G hG ω) ∧
          ¬Formation.formedBy (Formation.global G hG ω) K) ∧
        ∀ ω ∈ pass, ∀ ω' ∈ fail,
          (∀ t, 0 ≤ t → (Formation.global G hG ω).input t = Formation.input t ∧
            (Formation.global G hG ω').input t = Formation.input t) ∧
          ∀ c m, (((Formation.global G hG ω).native (Formation.horizon K) c).search m).event =
            (((Formation.global G hG ω').native (Formation.horizon K) c).search m).event) ∧
    ∀ K : ℕ, ¬(∀ᵐ ω ∂G.μ, Formation.formationCount (Formation.global G hG ω) ≤ K) := by
  refine ⟨Formation.candidate_blank.1,Formation.candidate_blank.2.1,
    Formation.candidate_blank.2.2.1,Formation.candidate_blank.2.2.2,
    Formation.recurring_joint,Formation.count_cutoff_measurable G hG,?_,
    Formation.no_finite_guarantee G hG⟩
  intro K hK
  obtain ⟨hp,hf⟩ := Formation.count_both_positive G hG K hK
  exact ⟨hp,hf,(Formation.positive_both G hG K hK).2.2⟩

end
end MindFormal.A695LearningValue
