import MindFormal.Example.A630MenuSearch.LaunchEvent
import MindTag
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory Set

/-- 11.14.1, paragraph 9 realized. On the same original Brownian ground,
positive writing, pulse and every required innovation remain present.
For any positive failure allowance this admitted seven-content family has
one-seed return, two-seed recruitment throughout [5,8], and old-view loss
at time 8. The two launches differ only in their declared initial seed.
Learning relations and all actual native pulses continue; no imposed
attention schedule, physical cap or supplied favorable history is used. -/
@[clause "11.14" 1]
theorem result_11_14_1_L634 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Launch.Coord) (hB : CompletedEquationGround B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ noise : ℝ, ∃ hn : 0 < noise, ∃ good : Set Ω,
      MeasurableSet good ∧ 1-ε ≤ B.μ.real good ∧
      ∀ ω ∈ good, ∀ two : Bool,
        Launch.Outcome two ((Launch.experiment B hB noise hn two).supportHistory ω) :=
  Launch.paired_event B hB hε
end
end MindFormal.A630MenuSearch
