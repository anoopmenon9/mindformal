import MindFormal.Run.A699Shared.NativeWait
import MindFormal.Run.A699Shared.NativeMeanAsymptotic
import MindFormal.Run.A699Shared.NormQuorumBounds
import MindFormal.Run.A699Shared.NormQuorumResidual
import MindFormal.Run.A699Shared.NativeBoundedQuorum
import MindFormal.Run.A699Shared.AdaptedQuorum
import MindFormal.Run.A699Shared.NativeRecruitTrigger
import MindFormal.Tools.A699Shared.QuorumInitial
import MindFormal.Example.A699Shared.ZeroTargetMean
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- L699/L714 G12 public construction for Sol consumers of 11.13.4-.5
and 11.14.7-.8. Takes complete native experiments on their original finite
Brownian banks, activity reflected only at zero, and each branch's printed
row and target certificates. Links, values, both event clocks, traces and
the causal world remain inside the supplied experiments and keep writing.

For SI5-SI7 it identifies the stopped and unrestricted native means,
proves the globally enclosed exponential rates, the exact constant-target
full/half Gaussian prefactors, and the target-at-awareness logarithmic
boundary. The zero-target example is an admitted complete family with
positive original innovations and both writers active. Eventual raw
awareness and finite mean require positive constant activity norms;
adapted loading directions are permitted.

For SF9-SF12 it constructs the simultaneous weak-threshold event, proves
the explicit finite Gaussian integral limit and its endpoint boundary,
derives the native original-filtration Brownian bank from positive
constant norms and zero cross-products, and proves whole-interval native
comparison, heterogeneous and like scalar-passage bounds, and the subset
shortfall price. The general adapted-loading branch retains its actual
row integrals and uses dependence-free counts and fresh stopped guarded
passages. It does not assign a Gaussian law to an adapted norm. Count
zero, count above population, one member and the zero deadline are covered.

For SF13-SF14 it proves recruitment after the actual native quorum cut,
with the protected-total first-exit argument and the full fresh-increment
price, the converse completion upper bound, finite-range truncated means
and inverse probability levels, and the global constant-norm residual
mean and geometric tail. Conditional block trials retain the full past
and current state; they are not independent restarted physical trials.

Sol instantiates the native adapters with its actual rows, whole target
enclosure and post-trigger rise certificate, then substitutes the proved
scalar or Gaussian evaluations. The finite-enclosure statements alone
make no unrestricted-mean or lasting-adoption claim. No desired law,
finite mean, quorum probability or native success event is supplied as
an input. The sole G12 check tag remains 11.13.4 in ContinuingAwareness. -/
theorem continuing_passage_quorum_G12 :
    (type_of% (@all_native_continuing_awareness)) ∧
    (type_of% (@native_wait_mean)) ∧
    (type_of% (@native_constant_target_mean)) ∧
    (type_of% (@native_mean_rates)) ∧
    (type_of% (@native_mean_asymptotic)) ∧
    (type_of% (@native_mean_boundary)) ∧
    (type_of% (@ouMeanPotential_prefactors)) ∧
    (type_of% (@ZeroTargetWitness.actual_mean)) ∧
    (type_of% (@quorum_gaussian_integral_limit)) ∧
    (type_of% (@sourceQuorumProbability_zero)) ∧
    (type_of% (@sourceQuorumProbability_tooMany)) ∧
    (type_of% (@sourceQuorumProbability_one)) ∧
    (type_of% (@sourceQuorumProbability_initial)) ∧
    (type_of% (@native_norm_quorum_comparison)) ∧
    (type_of% (@native_adapted_quorum_comparison)) ∧
    (type_of% (@native_norm_quorum_guard_bounds)) ∧
    (type_of% (@like_quorum_guard_bounds)) ∧
    (type_of% (@native_bounded_quorum_guard_bounds)) ∧
    (type_of% (@native_adapted_quorum_count_bounds)) ∧
    (type_of% (@native_norm_quorum_shortfall)) ∧
    (type_of% (@native_trigger_completion)) ∧
    (type_of% (@native_completion_upper)) ∧
    (type_of% (@truncated_mean_bounds)) ∧
    (type_of% (@probabilityDeadline_bracket)) ∧
    (type_of% (@native_norm_quorum_time_bounds)) ∧
    (type_of% (@native_quorum_geometric_tail)) ∧
    (type_of% (@native_quorum_residual_certificate)) :=
  ⟨@all_native_continuing_awareness, @native_wait_mean, @native_constant_target_mean,
    @native_mean_rates, @native_mean_asymptotic, @native_mean_boundary,
    @ouMeanPotential_prefactors, @ZeroTargetWitness.actual_mean,
    @quorum_gaussian_integral_limit, @sourceQuorumProbability_zero,
    @sourceQuorumProbability_tooMany, @sourceQuorumProbability_one,
    @sourceQuorumProbability_initial, @native_norm_quorum_comparison,
    @native_adapted_quorum_comparison, @native_norm_quorum_guard_bounds,
    @like_quorum_guard_bounds, @native_bounded_quorum_guard_bounds,
    @native_adapted_quorum_count_bounds, @native_norm_quorum_shortfall,
    @native_trigger_completion, @native_completion_upper, @truncated_mean_bounds,
    @probabilityDeadline_bracket, @native_norm_quorum_time_bounds,
    @native_quorum_geometric_tail, @native_quorum_residual_certificate⟩

end
end MindFormal.A699Shared
