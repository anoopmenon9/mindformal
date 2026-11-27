import MindFormal.Tools.A764RetentionMonotone.Orbit
import MindFormal.Tools.A764RetentionMonotone.Modes
import MindFormal.Run.A764RetentionMonotone.Remainder
import MindFormal.Run.A764RetentionMonotone.NativeOrbit
import MindFormal.Chapters.Ch07.RateSpectra
set_option linter.style.header false

/-! # G15 — observable complete monotonicity (ORDER L764)

**Takes.** (a) Any specified scalar retention read `V` over delay, finite and
continuous at zero. (b) An actual delay semigroup on complete information
(`DelayOrbit`): one Markov delay continuation `K e` for every delay `e`, carrying
the actual law of complete information after delay `d` to that after `d + e`, and a
bounded measurable probe read `H`; for the derivative form, its generator domains
(`GeneratorChain`): bounded measurable `H₀ = H, H₁, H₂, …` with `Hⱼ₊₁` the strong
(supremum-norm) delay generator applied to `Hⱼ`. (c) A finite constant-coefficient
linear read `c ⬝ Y(d)` of a trajectory of `Y' = A Y`. (d) Any complete native
experiment of EQUATIONS' mind (`History`), a member, content, trace weights and onset.

**Provides.** (1) The scalar criterion at continuity at zero only
(`mixture_iff_completelyMonotone`, `mixture_mass`): positive mixture
`∫ e^{-zd} dμ(z)` exactly when completely monotone, `μ` unique, its mass the read at
zero; finite
spectra are their own measures, a single exponential (a constant included) is
exactly one atom, a baseline plus a decaying exponential two atoms, one at zero
(`finite_spectrum_measure`, `exponential_iff_one_atom`, `baseline_two_atoms`); the
hazard of a positive read is the surviving mixture's mean rate, its derivative minus
that rate's variance (`hazard_eq_mean`, `hazard_hasDerivAt`); the Gamma spectrum gives
the power family (`gamma_laplace`) and no finite spectrum equals a nonconstant power
curve (`finite_ne_power`). (2) The semigroup correspondence for the delayed
observable `F(d) = ∫ H d(law d)`: mixed forward differences are the law integrated
against `(K_{e₁} - 1)⋯(K_{eₙ} - 1) H` (`fwdDiffList_read`); on the generator domains
`F` is smooth on positive delays with `F⁽ʲ⁾(d) = ∫ Hⱼ d(law d)` and continuous on
`[0, ∞)` (`chain_iteratedDeriv`, `chain_contDiffOn`, `chain_continuousOn`); so `F`
is completely monotone, equivalently a positive mixture with unique measure,
exactly when `(-1)ʲ ∫ Hⱼ d(law d) ≥ 0` for all `j` and `d > 0`
(`chain_completelyMonotone_iff`, `chain_mixture_iff`), and without differentiability
exactly when every mixed difference of the continuation alternates and `F` is
continuous at zero (`orbit_mixture_iff_differences`). (3) The native delay semigroup:
on a complete native experiment whose world emits one constant input from the onset
`p`, with the restart's well-posed coupling, the laws of complete information after
each delay form a `DelayOrbit` whose continuation of duration `e` is the restart
kernel, the conditional law of the next complete information at every cut
(`nativeOrbit`, `nativeOrbit_restart`, `nativeOrbit_law`, `nativeOrbit_kernel`), and
whose delayed observable is the actual mean of the probe read after the delay
(`nativeOrbit_read`). (4) The finite linear read: a positive mixture, equivalently
completely monotone, exactly when it is `∑ w_z e^{-zd}` over the nonnegative real
decay rates `z` with `-z` an eigenvalue of `A`, `w_z ≥ 0`; its measure is carried by
those poles and its residues are the measure's atoms (`mixture_carried_by_poles`,
`linearRead_mixture_iff`, `linearRead_completelyMonotone_iff`,
`linearRead_residues`); canceled modes do not count and each condition is needed
(`canceled_mode`, `jordan_mode`, `negative_residue`, `complex_mode`); a finite sum over
distinct rates is a mixture exactly when its weights are nonnegative
(`finite_sum_mixture_iff`). (5) D4 on the actual run: the initial-profile remainder
decays exactly as `e^{-λd} r(λ, p)` (`native_remainder`); a nonnegative linear read
of the remainders is a finite positive mixture at the trace rates, pathwise and in
mean (`remainderRead_spectrum`, `remainderRead_mean_spectrum`), and a linear read of
them is a mixture exactly when every weight times its onset trace is nonnegative
(`remainderRead_mixture_iff`).

**Proved scope.** Every scalar read; every Markov delay orbit on any measurable
space of complete information and every bounded measurable probe read; every finite
real constant-coefficient system and linear read; every complete native experiment
of EQUATIONS' mind, any member, content, rate, onset and delay, all writers, values,
pool terms, IV/V events and both clocks moving, activity reflected at zero only,
links and values unbounded; for (3) any experiment with a constant input from the
onset on, under OM1/GN6's well-posed coupling. No monotonicity, positive spectral
weight or mixture representation is assumed anywhere: each is derived from, or
shown equivalent to, the semigroup's, the system's or the run's own conditions.

**Instantiation.** A consumer with a native delay supplies its experiment, floor,
constant delay input from the onset and the restart's well-posed coupling to
`nativeOrbit` and applies `chain_mixture_iff` or `orbit_mixture_iff_differences` to
its probe read (its recall read when RC1.3's transition product identifies it); a
consumer with any other delay family supplies its own `DelayOrbit`; a linear read
applies `linearRead_mixture_iff`; a trace read applies `remainderRead_mixture_iff`. -/
