import MindFormal.Chapters.Ch07.A760RecallComparison.Contract
import MindTag
set_option linter.style.header false

namespace MindFormal.A760RecallComparison
noncomputable section

/-- 12.19.4; L760 G14. P: any complete native experiment on EQUATIONS' mind (finitely many original
Brownian sources, its own run with every writer, value, trace, pool term and IV/V event and both
clock records, activity reflected at zero only, links and values unbounded), a member and sought
content, a probe `[p, p + ℓ]` after the history and delay, and any level `α`. H: target curves
known at the onset bounding the actual full target before the first arrival on an enclosure event
whose failure, given the onset information, is at most `ε` (known at the onset). C: the recall
probability is the average over the actual preparations of the killed read `P(arrival | ℱ p)`. For
any activity loading, almost surely `max(𝔉[0], [𝔉[lo] - ε]₊) ≤ P(arrival | ℱ p) ≤
min(𝔉[1 - g], 𝔉[hi] + ε, 1)`, `𝔉[c]` the reflected comparison's conditional passage probability from
the actual entering activity driven by the actual innovation after `p`, and the averages bound the
recall probability (RC1.4 with the universal zero and `1 - g` comparisons). At a constant
activity-noise norm `𝔉` is G10's exact passage function at the entering activity (SE4–SE6); at a
deterministic norm `χ(t)` bounded away from zero, `1 - 𝔉` below the level is the limit of 11.11's
SE5 dyadic Gaussian integrals on the probe's clock `𝒱ₚ(z) = ∫₀^z e^{2νw}χ(p + w)² dw`, and `𝔉 = 1`
for an initially aware target; for any loading of norm at most `G`, which C1's admitted bound
supplies, it lies between 11.11's SE7 bounds `[1 - 2exp(-[D - α]₊²/(8V))]₊` and
`min{1, 2exp(-[α - D]₊²/(8V))}`, `V = G²(e^{2νℓ} - 1)/(2ν)`, `D` the reference maximum. The learned
state enters through the target, the clipped share of useful support against competing load, so
certified support and load bounds give `[X⁻/(X⁻ + G⁺) - g]₊` and `[X⁺/(X⁺ + G⁻) - g]₊`. At `α ≤ 0`
both bounds are one. No Brownian motion is conditioned on success, a future attention sequence or
the enclosure, and no write is deleted. Supplied steps: none. -/
@[clause "12.19" 4]
theorem result_12_19_4_L760 :
    (type_of% (@probeRead_eq_average)) ∧ (type_of% (@probe_average_bracket)) ∧
    (type_of% (@probe_exact_bracket)) ∧ (type_of% (@condProb_comparison_clock)) ∧
    (type_of% (@condProb_comparison_aware)) ∧ (type_of% (@probe_spread_bracket)) ∧
    (type_of% (@exists_boundedLoading)) ∧ (type_of% (@target_eq_share)) ∧
    (type_of% (@enclosure_of_support_load)) ∧ (type_of% (@probe_aware_one)) :=
  ⟨@probeRead_eq_average, @probe_average_bracket, @probe_exact_bracket,
    @condProb_comparison_clock, @condProb_comparison_aware, @probe_spread_bracket,
    @exists_boundedLoading, @target_eq_share, @enclosure_of_support_load, @probe_aware_one⟩

/-- 12.20.6; L760 G14. P: a family of complete native experiments on EQUATIONS' mind indexed by the
delay, on one original Brownian ground, each with its own history, delay and cue-only probe, and a
criterion `π`. H: at each delay, RC1.4's enclosure data known at its onset. C: recovery after delay
`d` at criterion `π` is the actual recall probability reaching `π`; RC1.4's averaged certificates
bracket that probability (for any loading the comparison form; at a constant norm G10's exact
passage function; at a deterministic norm SE5's Gaussian-integral limit on the probe's clock; for a
loading of norm at most `G` 11.11's SE7 bounds); a lower certificate at or
above `π` proves recovery at `d`, and an upper certificate below `π` throughout a set of delays
proves no recovery anywhere on it. A failed lower certificate alone is not a no-recovery proof: with
an empty enclosure event and failure one the lower certificate is valid and equals zero. The
certificates' targets come from support and load bounds, so both support changes and load changes
are retained. Supplied steps: none. -/
@[clause "12.20" 6]
theorem result_12_20_6_L760 :
    (type_of% (@recovery_at_criterion)) ∧ (type_of% (@criterion_of_certificates)) ∧
    (type_of% (@probe_exact_bracket)) ∧ (type_of% (@condProb_comparison_clock)) ∧
    (type_of% (@condProb_comparison_aware)) ∧ (type_of% (@probe_spread_bracket)) ∧
    (type_of% (@lower_certificate_trivial)) ∧ (type_of% (@enclosure_of_support_load)) :=
  ⟨@recovery_at_criterion, @criterion_of_certificates, @probe_exact_bracket,
    @condProb_comparison_clock, @condProb_comparison_aware, @probe_spread_bracket,
    @lower_certificate_trivial, @enclosure_of_support_load⟩

/-- 12.23.8; L760 G14. P: a complete native experiment on EQUATIONS' mind after an acquisition
history and cue-only practice, the member, and any continuing reference of the member's drift
restarted at the end of practice and carried through the later delay and probe. C: the reference
recalls exactly when RC2.4's complete probe margin is nonnegative, its probe activity being the
exact convolution of the complete share target. The actual recall after each later delay is the
average of the killed read and is bracketed by RC1.4's certificates (any loading; exact at a
constant norm; SE5's Gaussian-integral limit at a deterministic norm; SE7 for bounded loading);
recovery at criterion `π` is that probability reaching `π`,
proved by a lower certificate at or above `π` and excluded on a set of delays by an upper
certificate below `π` throughout it. The former weight is restored by `t` exactly when
`e^{-𝒬(t)}[W_post + ∫₀ᵗ e^{𝒬}𝔥] ≥ W_acq` (RC5.8); a lost weight is not restored where the net delay
write is nonpositive, and a zero coefficient balance leaves it unchanged. The reference's
regularity is the member's admission. Supplied steps: none. -/
@[clause "12.23" 8]
theorem result_12_23_8_L760 :
    (type_of% (@member_reference_recall)) ∧ (type_of% (@probeRead_eq_average)) ∧
    (type_of% (@recovery_at_criterion)) ∧ (type_of% (@probe_exact_bracket)) ∧
    (type_of% (@condProb_comparison_clock)) ∧ (type_of% (@condProb_comparison_aware)) ∧
    (type_of% (@probe_spread_bracket)) ∧ (type_of% (@member_reference_weight)) :=
  ⟨@member_reference_recall, @probeRead_eq_average, @recovery_at_criterion,
    @probe_exact_bracket, @condProb_comparison_clock, @condProb_comparison_aware,
    @probe_spread_bracket, @member_reference_weight⟩

end
end MindFormal.A760RecallComparison
