import MindFormal.Run.A595Carried.ActCohort
import MindFormal.Example.A595Carried.ActiveCohort
import MindFormal.Example.A595Carried.ReleaseCounterexample
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section

/-- 12.30.22, RC10.19--22. P: a complete original-ground history and its
verified full-writer CorridorControl; finite original sources are instances,
and the given-history interface is unchanged. H: coefficient/bracket,
entering-error, signed activity-floor reflection, cumulative mode/received
input discrepancy, artificial-clearance and complete read/release/rival
margins, exactly as quantified in the component theorems. No successful
native event, threshold sandwich, state tube or no-exit result is supplied.
C: C produces one measurable original-row event. Complete target exclusion
through every eligible time bounds actual act probability by its failure,
even with other acts. At the actual carried release, induction derives all
native timed habit records; the inclusive lattice has 1+floor((H-d)/theta)
points when H>=d. The same-run reference inequalities include all returned
input and vector learning. For a threshold cohort the literal native search,
full read tube, monotone reference, actual release in [d,H] and all output
rivals derive both threshold inclusions before integration, giving
error/width+failure with no independence of the joint good event and cohort.
The exact active family has .00401 error at eighteen positive original
loadings 1e-8 and allowance 1e-10, failure 36 exp(-50). The constructed
release counterexample has pause 2, cue onset 1, last acts 0/.01, releases
1/1.01 and deadline 1, identical increasing scores .3+.01t and uniform
thresholds [.1,.2], yet native probabilities 1/0. Thus score error alone
cannot replace the release certificate. Steps: none. -/
@[clause "12.30" 22]
theorem result_12_30_22_L598 :
    (type_of% (@complete_act_exclusion)) ∧
    (type_of% (@first_endpoint_band)) ∧
    (type_of% (@actual_habit)) ∧
    (type_of% (@complete_habit)) ∧
    (type_of% (@actual_habit_complete)) ∧
    (type_of% (@actual_habit_count)) ∧
    (type_of% (@release_lattice_count)) ∧
    (type_of% (@complete_cohort_certificate)) ∧
    (type_of% (@Active.cohort_certificate)) ∧
    (type_of% (@ReleaseCounterexample.release_counterexample)) :=
  ⟨@complete_act_exclusion,@first_endpoint_band,@actual_habit,@complete_habit,@actual_habit_complete,@actual_habit_count,
    @release_lattice_count,@complete_cohort_certificate,@Active.cohort_certificate,
    ReleaseCounterexample.release_counterexample⟩

end
end MindFormal.A595Carried
