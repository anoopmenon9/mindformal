import MindTag
import MindFormal.Example.A695LogicPaper.GroupClassical

set_option linter.style.header false

namespace MindFormal.A695LogicPaper

/-- Arbitrary finite equal groups and a finite retained-card word battery.
The construction chooses finite positive mixing, acquisition, query and
live parameters for any positive error allowance. Every word starts from
the original zero bank and is tested on its native history; the one joint
event pays the sum of the actual acquisition/read prices. Below one half,
the majority map is precisely positive atomic classical consequence under
the declared within-group equivalences. Its structural rules and settled
resource constraint are proved separately at their stated scopes. No
negation, implication, transient capacity bound or independence is supplied. -/
@[clause "06.17" 12]
theorem result_06_17_12_L696 :
    (type_of% @Grouped.finite_classical_family) ∧
    (type_of% @Grouped.resolvent_formula) ∧
    (type_of% @Grouped.mixing_error) ∧
    (type_of% @Grouped.finite_acquisition) ∧
    (type_of% @Grouped.read_margins) ∧
    (type_of% @Grouped.word_count) ∧
    (type_of% @Grouped.entails_iff_closure) ∧
    (type_of% @Grouped.closure_empty) ∧
    (type_of% @Grouped.closure_extensive) ∧
    (type_of% @Grouped.closure_monotone) ∧
    (type_of% @Grouped.closure_idempotent) ∧
    (type_of% @Grouped.closure_insert) ∧
    (type_of% @Grouped.closure_two_context_cut) ∧
    (type_of% @Grouped.no_empty_atom) ∧
    (type_of% @Grouped.settled_resource) :=
  ⟨@Grouped.finite_classical_family,@Grouped.resolvent_formula,@Grouped.mixing_error,
    @Grouped.finite_acquisition,@Grouped.read_margins,@Grouped.word_count,
    @Grouped.entails_iff_closure,@Grouped.closure_empty,@Grouped.closure_extensive,
    @Grouped.closure_monotone,@Grouped.closure_idempotent,@Grouped.closure_insert,
    @Grouped.closure_two_context_cut,@Grouped.no_empty_atom,@Grouped.settled_resource⟩

end MindFormal.A695LogicPaper
