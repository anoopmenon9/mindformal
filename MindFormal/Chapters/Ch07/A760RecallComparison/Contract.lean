import MindFormal.Chapters.Ch07.A760RecallComparison.Recovery
import MindFormal.Chapters.Ch07.A760RecallComparison.Clock
set_option linter.style.header false

/-! # G14 — native recall and recovery comparison (ORDER L760)

**Takes.** Any complete native experiment on EQUATIONS' mind (`CompleteExperiment`: finitely many
original Brownian sources on one filtration, the run's own paths with every writer, value, trace,
pool term and native IV/V event, both clock records, causal world input; activity reflected at zero
only, links and values unbounded), a member `a` and sought content `i` with the zero activity floor
and no cap, a probe window `[p, p + ℓ]` after its history and delay, and a level `α`. For the
bracket: target curves `lo, hi` known at the onset (jointly measurable in the information `ℱ p` and
time, interval integrable) bounding the actual full target before the first arrival on an
enclosure event `G` (`ProbeEnclosure`), and a failure allowance `ε` known at the onset with
`P(Gᶜ | ℱ p) ≤ ε`. For the exact value: a constant positive norm `χ` of the content's actual loading
row (`ConstantNorm`, the direction may read the whole state), or a deterministic norm `χ(t)` bounded
away from zero on finite intervals (`DeterministicNorm`). For SE7: a bound `G` on that norm
(`BoundedLoading`; every admitted member has one, `exists_boundedLoading`) and nonnegative curves.

**Provides.** (1) The killed recall read: the recall probability `probeRead` is the average over the
actual preparations of `P(arrival in the probe | ℱ p)` (`probeRead_eq_average`). (2) The comparison
(`probeComparison`): the reflected scalar process from the actual entering activity `x_i(p)`, driven
by the content's actual innovation after `p` (`probeDriver`), with a target curve known at `p`; the
actual activity solves the reflected equation over the probe (`probe_dynamics`) and is ordered
between the comparisons before its first arrival (`probe_prefix`). (3) RC1.4's bracket for any
loading: almost surely `max(𝔉[0], [𝔉[lo] - ε]₊) ≤ P(arrival | ℱ p) ≤ min(𝔉[1-g], 𝔉[hi] + ε, 1)`,
`𝔉[c]` the comparison's conditional passage probability, and its average bounds `probeRead`
(`probe_bracket`, `probe_universal`, `probe_average_bracket`). (4) At a constant norm, `𝔉[c]` is
G10's exact passage function `actualPassage` at `x_i(p)`, evaluated by SE4–SE6 (11.11.3's tags):
the normalized innovation's increments after `p` are independent of `ℱ p` with the path law from
zero, and the entering state is frozen (`condProb_comparison_exact`, `probe_exact_bracket`). At a
deterministic norm `χ(t)`, the probe driver's transform is independent of `ℱ p` (deterministic
brackets at both ends of its increments) and is, on almost every sample, a Brownian motion read on
the probe's clock `𝒱ₚ(z) = ∫₀^z e^{2νw}χ(p + w)² dw`; so `1 - 𝔉[c]` at `x_i(p) < α` is the limit of
SE5's dyadic Gaussian integrals with variances `𝒱ₚ(z_ℓ) - 𝒱ₚ(z_{ℓ-1})`, and `𝔉[c] = 1` at
`x_i(p) ≥ α` (`condProb_comparison_clock`, `condProb_comparison_aware`). (5) For
a loading of norm at most `G`, `𝔉[c]` lies between SE7's `[1 - 2exp(-[D - α]₊²/(8V))]₊` and
`min{1, 2exp(-[α - D]₊²/(8V))}`, `V = G²(e^{2νℓ} - 1)/(2ν)`, `D` the deterministic reference's
maximum from `x_i(p)`: the reflected deviation bound and the conditional exponential tail of the
weighted native row's Itô integral on the fresh window (`condProb_comparison_spread`,
`probe_spread_bracket`). (6) The target is the clipped share of useful support against competing
load (`target_eq_share`); certified support and load bounds give the enclosure
(`enclosure_of_support_load`). (7) At `α ≤ 0` the read and every comparison probability are one
(`probe_aware_one`). (8) Recovery at a criterion over a family of delays with these certificates,
and a valid zero lower certificate (`recovery_at_criterion`, `criterion_of_certificates`,
`lower_certificate_trivial`). (9) On any continuing reference of the member's drift: RC2.4's
recall condition and RC5.8's weight condition, regularity from the member's admission
(`member_reference_recall`, `member_reference_weight`).

**Proved scope.** Every admitted mind of EQUATIONS with its complete native run; every probe onset,
duration and level; every target curve known at the onset and every enclosure with its conditional
failure; any activity loading for (1)–(3), (6)–(8); constant positive norm, or deterministic norm
bounded away from zero on finite intervals with a positive probe duration and nonnegative curves,
for (4); norm bounded by `G` for (5), which holds with C1's admitted bound. Nothing is conditioned
on a future success, attention sequence or enclosure; no write, trace, value or native event is
removed.

**Instantiation.** A consumer supplies its experiment `E`, the member and content with the floor
premises, the probe `p, ℓ`, the level, and its enclosure data (from support and load bounds via
`enclosure_of_support_load`, or the universal curves), and reads off the bracket in the form its
noise hypothesis permits. -/
