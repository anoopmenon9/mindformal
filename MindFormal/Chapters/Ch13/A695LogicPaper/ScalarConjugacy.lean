import MindTag
import MindFormal.Run.A695LogicPaper.UnitCovariance
import MindFormal.Run.A695LogicPaper.UnitPrefixes

set_option linter.style.header false

namespace MindFormal.A695LogicPaper

/-- Positive hidden units carry every admitted primitive, the full drift
and original diffusion, and each native stopped prefix on the same world.
The inverse carries every possible extension back; compatible prefix
lifetimes and the global value infinity agree. The complete-experiment
branch is universal, hence includes every declared global realization
once its physical equations have been verified. Activities, D4, inherited
pulses/releases, priorities and both timed records are retained. Signed
learned coordinates remain unbounded and each nonzero hidden reading
changes at a nonunit scale. No new world solver is assumed or asserted. -/
@[clause "07.2" 2]
theorem result_07_2_2_L696 :
    (type_of% @Units.native_conjugacy) ∧
    (type_of% @UnitTransport.drift) ∧
    (type_of% @UnitTransport.inputs) ∧
    (type_of% @UnitTransport.residual) ∧
    (type_of% @UnitTransport.writer_factors) ∧
    (type_of% @Units.original_loading) ∧
    (type_of% @Units.full_covariance) ∧
    (type_of% @Units.stopped_covariance) ∧
    (type_of% @Units.inverse_instance) ∧
    (type_of% @Units.NativePrefix.extends_rescale) ∧
    (type_of% @Units.NativePrefix.extends_pullback) ∧
    (type_of% @Units.NativePrefix.maximal_iff) ∧
    (type_of% @Units.NativePrefix.compatible_rescale) ∧
    (type_of% @Units.NativePrefix.lifetime_rescale) ∧
    (type_of% @Units.NativePrefix.global_iff) ∧
    (type_of% @Units.hidden_readings) :=
  ⟨@Units.native_conjugacy, @UnitTransport.drift, @UnitTransport.inputs,
    @UnitTransport.residual, @UnitTransport.writer_factors, @Units.original_loading,
    @Units.full_covariance, @Units.stopped_covariance, @Units.inverse_instance,
    @Units.NativePrefix.extends_rescale, @Units.NativePrefix.extends_pullback,
    @Units.NativePrefix.maximal_iff, @Units.NativePrefix.compatible_rescale,
    @Units.NativePrefix.lifetime_rescale, @Units.NativePrefix.global_iff, @Units.hidden_readings⟩

end MindFormal.A695LogicPaper
