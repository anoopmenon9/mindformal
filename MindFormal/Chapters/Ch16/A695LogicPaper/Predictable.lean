import MindFormal.Chapters.Ch16.A695LogicPaper.PredictableNative
import MindTag

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section

/-- 19.60.6. The otherwise-predictable corner allowed by C2: two full
native programs share their original Brownian innovations. Each computes
the two-action optimizer and its sampler; their actual written words agree.
The ideal action has fair marginals and the native discrepancy can be made
arbitrarily small by choosing one positive admitted member for the finite
battery. Matching the copied word pays -1 even on malformed submissions,
below security value zero. No conditional privacy is inferred from fairness.
This is shared-source predictability, not an added public-message protocol. -/
@[clause "19.60" 6]
theorem result_19_60_6_L696 :
    (type_of% @PublicDraw.predictable_native_exists) ∧
    (type_of% @PublicDraw.copied_native_payment) ∧
    (type_of% @PublicDraw.playerAction_eq) :=
  ⟨@PublicDraw.predictable_native_exists,@PublicDraw.copied_native_payment,
    @PublicDraw.playerAction_eq⟩

end
end MindFormal.A695LogicPaper
