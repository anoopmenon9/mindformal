import MindFormal.Example.A699Shared.CommonLoss
import MindFormal.Run.A699Shared.NativeLoss
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- 05.26.9; L699 G04. P: a positive holding requirement and the admitted
additive-noise subclass with constant positive activity loading. H: the
general adapter takes an actual complete native experiment, with zero-only
activity reflection and that printed constant original-source row; the
explicit family constructs admission and the complete run on every
completed original finite Brownian ground. C: activity falls below the
requirement arbitrarily late almost surely, and perpetual survival from
any finite, even path-dependent, start has probability zero. The original
full target is bounded by 1-g without freezing its input, pool or writers.
Absorbing OU exit probabilities, an increasing upper boundary, and
pathwise comparison prove this infinite-time statement. The compatible
family retains positive activity/link/value noise and II/III/D4, both
clocks and actual input; its activity also recovers arbitrarily late.
Sol uses `native_perpetual_loss`/`native_eventual_survival_null` or the
constructed `CommonNoise.perpetual_witness`. This refutes a universal
indefinite extension of finite-horizon small-noise guarantees; it makes
no such claim for every state-dependent loading. Supplied steps: none. -/
@[clause "05.26" 9]
theorem result_05_26_9_L699 :
    (type_of% (@native_perpetual_loss)) ∧
    (type_of% (@native_eventual_survival_null)) ∧
    (type_of% (@CommonNoise.perpetual_witness)) ∧
    (type_of% (@CommonNoise.ae_activity_loss)) ∧
    (type_of% (@CommonNoise.ae_recurrent_activity)) :=
  ⟨@native_perpetual_loss, @native_eventual_survival_null,
    @CommonNoise.perpetual_witness, @CommonNoise.ae_activity_loss,
    @CommonNoise.ae_recurrent_activity⟩

end
end MindFormal.A699Shared
