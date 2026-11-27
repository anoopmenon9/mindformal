import MindFormal.Chapters.Ch07.A764RetentionMonotone.Contract
import MindTag
set_option linter.style.header false

namespace MindFormal.A764RetentionMonotone
noncomputable section

/-- 12.20.8; L764 G15. P: a specified scalar retention read over delay, finite and
continuous at zero; an actual delay semigroup, one Markov delay continuation `K e` for
every delay carrying the actual law of complete information after delay `d` to that
after `d + e`, with a bounded measurable probe read `H`; a finite constant-coefficient
linear read `c ⬝ Y(d)` of a trajectory of `Y' = A Y`; any complete native experiment of
EQUATIONS' mind (finitely many original Brownian sources, its own run with every
writer, value, trace, pool term and IV/V event and both clock records, activity
reflected at zero only, links and values unbounded). H: for the derivative form, the
generator domains, bounded measurable `H₀ = H, H₁, …` with `Hⱼ₊₁` the strong
(supremum-norm) delay generator applied to `Hⱼ`; for the native semigroup, a constant
input from the delay onset and OM1/GN6's well-posed coupling of every native
continuation. C: (i) the read is a positive mixture `∫ e^{-zd} dμ(z)` exactly when it
is completely monotone, `μ` unique with mass the read at zero; a finite nonnegative
exponential sum is its own measure, a single exponential (a constant included) is
exactly a one-atom mixture and a baseline plus one decaying exponential has two atoms,
one at zero; for a positive read the hazard `-V'/V` is the mean rate of the surviving
mixture `e^{-zd} dμ / V(d)`, a probability law, and its derivative is minus that rate's
variance; the Gamma spectrum gives the power family `(a/(a+d))ᵏ`, and no finite
nonnegative spectrum equals a nonconstant power curve `c (1 + θd)^{-a}`. (ii) For the
delayed observable `F(d) = ∫ H d(law d)` every mixed forward difference is
`∫ (K_{e₁} - 1)⋯(K_{eₙ} - 1) H d(law d)`; on the generator domains `F` is smooth on
positive delays with `F⁽ʲ⁾(d) = ∫ Hⱼ d(law d)` and continuous on `[0, ∞)`, so `F` is
completely monotone, equivalently a positive mixture with unique measure, exactly when
`(-1)ʲ ∫ Hⱼ d(law d) ≥ 0` for every `j` and `d > 0`, a test on the full delay generator
with its writers, noise and probe; without differentiability, exactly when every mixed
difference of the continuation alternates and `F` is continuous at zero. On a native
constant-input delay the laws of complete information after each delay are carried by
the restart kernels, each the conditional law of the next complete information at
every cut, and `F(d)` is the actual mean of the probe read after the delay. (iii) A
finite linear read is a positive mixture, equivalently completely monotone, exactly
when it is `∑ w_z e^{-zd}` over nonnegative real decay rates `z` with `-z` an
eigenvalue of `A` and every `w_z ≥ 0`: real nonnegative observable poles, nonnegative
residues, no surviving Jordan polynomial; its measure is carried by those poles, with
the residues as atoms; canceled modes do not count (a read cancelling a growing mode is
a mixture) while a surviving Jordan polynomial `d e^{-d}`, a negative residue
`e^{-d} - e^{-2d}` and complex poles `e^{-d} cos d` each fail; a finite sum over
distinct rates is a mixture exactly when its weights are nonnegative. (iv) On every
complete native experiment D4's initial-profile remainder
`r(λ, p + d) - λ ∫_p^{p+d} e^{-λ(p+d-s)} x(s) ds` is exactly `e^{-λd} r(λ, p)`, the raw
trace keeping the convolution; a nonnegative linear read of the remainders is a finite
positive mixture with atoms at the trace rates, pathwise and, for a finite read, in
mean, and a linear read of them is a mixture exactly when every rate's weight times
its onset trace is nonnegative. No monotonicity, positive spectral weight or mixture
is assumed. Supplied steps: none. -/
@[clause "12.20" 8]
theorem result_12_20_8_L764 :
    (type_of% (@mixture_iff_completelyMonotone)) ∧ (type_of% (@mixture_mass)) ∧
    (type_of% (@finite_spectrum_measure)) ∧ (type_of% (@exponential_iff_one_atom)) ∧
    (type_of% (@baseline_two_atoms)) ∧ (type_of% (@surviving_probability)) ∧
    (type_of% (@hazard_eq_mean)) ∧ (type_of% (@hazard_hasDerivAt)) ∧
    (type_of% (@gamma_laplace)) ∧ (type_of% (@finite_ne_power)) ∧
    (type_of% (@DelayOrbit.fwdDiffList_read)) ∧
    (type_of% (@DelayOrbit.orbit_mixture_iff_differences)) ∧
    (type_of% (@DelayOrbit.chain_iteratedDeriv)) ∧ (type_of% (@DelayOrbit.chain_contDiffOn)) ∧
    (type_of% (@DelayOrbit.chain_continuousOn)) ∧
    (type_of% (@DelayOrbit.chain_completelyMonotone_iff)) ∧
    (type_of% (@DelayOrbit.chain_mixture_iff)) ∧
    (type_of% (@nativeOrbit_restart)) ∧ (type_of% (@nativeOrbit_law)) ∧
    (type_of% (@nativeOrbit_kernel)) ∧ (type_of% (@nativeOrbit_read)) ∧
    (type_of% (@mixture_carried_by_poles)) ∧ (type_of% (@linearRead_mixture_iff)) ∧
    (type_of% (@linearRead_completelyMonotone_iff)) ∧ (type_of% (@linearRead_residues)) ∧
    (type_of% (@canceled_mode)) ∧ (type_of% (@jordan_mode)) ∧
    (type_of% (@negative_residue)) ∧ (type_of% (@complex_mode)) ∧
    (type_of% (@finite_sum_mixture_iff)) ∧
    (type_of% (@native_remainder)) ∧ (type_of% (@remainderRead_spectrum)) ∧
    (type_of% (@remainderRead_mean_spectrum)) ∧ (type_of% (@remainderRead_mixture_iff)) :=
  ⟨@mixture_iff_completelyMonotone, @mixture_mass, @finite_spectrum_measure,
    @exponential_iff_one_atom, @baseline_two_atoms, @surviving_probability, @hazard_eq_mean,
    @hazard_hasDerivAt,
    @gamma_laplace, @finite_ne_power, @DelayOrbit.fwdDiffList_read,
    @DelayOrbit.orbit_mixture_iff_differences, @DelayOrbit.chain_iteratedDeriv,
    @DelayOrbit.chain_contDiffOn, @DelayOrbit.chain_continuousOn,
    @DelayOrbit.chain_completelyMonotone_iff, @DelayOrbit.chain_mixture_iff,
    @nativeOrbit_restart, @nativeOrbit_law, @nativeOrbit_kernel, @nativeOrbit_read,
    @mixture_carried_by_poles, @linearRead_mixture_iff, @linearRead_completelyMonotone_iff,
    @linearRead_residues, @canceled_mode, @jordan_mode, @negative_residue, @complex_mode,
    @finite_sum_mixture_iff, @native_remainder, @remainderRead_spectrum,
    @remainderRead_mean_spectrum, @remainderRead_mixture_iff⟩

end
end MindFormal.A764RetentionMonotone
