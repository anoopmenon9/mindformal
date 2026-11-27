import MindTag
import MindFormal.Example.A695LogicPaper.Transfer

set_option linter.style.header false

namespace MindFormal.A695LogicPaper

/-- The native finite perturbation family, at every finite port count.
The neutral finite acquisition certificate is supplied as printed; the
live read, first focus, first act and literal ensuing return are derived.
Both value rates, original independent positive sources and gain are live. -/
@[clause "06.17" 10]
theorem result_06_17_10_L696 :
    (type_of% @Live.finite_native_transfer) ∧
    (type_of% @Live.live_source_distinct) ∧
    (type_of% @Live.original_loading_positive) ∧
    (type_of% @Live.unequal_value_rates) ∧
    (type_of% @Live.gain_not_constant) ∧
    (type_of% @Live.primary_delivery_positive) :=
  ⟨@Live.finite_native_transfer,@Live.live_source_distinct,@Live.original_loading_positive,
    Live.unequal_value_rates,@Live.gain_not_constant,@Live.primary_delivery_positive⟩

end MindFormal.A695LogicPaper
