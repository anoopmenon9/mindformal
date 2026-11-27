import MindFormal.Chapters.Ch07.A775KilledProbe.Contract
import MindTag
set_option linter.style.header false

namespace MindFormal.A775KilledProbe
noncomputable section

/-- 12.19.3; L775 G13. P: any complete native experiment on EQUATIONS' mind (finitely many
original Brownian sources, its own run with every writer, value, trace, pool term and IV/V event
and both clock records, activity reflected at zero only, links and values unbounded) whose world is
an exogenous program; a finite history of segments from time zero (episodes, gaps, the delay) ending
at the onset `p`; a cue-only probe `[p, p + ℓ]`; a member, target content and level `α`. H: for each
segment and the probe, the restart's measurably pathwise well-posed coupling for the world from its
boundary. C: the recall probability is `μ₀ K₁ ⋯ K_m [1 - Q 1]`, equivalently `1 - Q 1` integrated
against `μ₀ K₁ ⋯ K_m`: `μ₀` the law of the complete initial information (every mind's state, both
remaining releases, live pulses), `K_b` the history's complete transition over segment `b`, `Q` the
probe killed at first target awareness (the paths with no hit, every coordinate moving normally on
them; killed plus hit is the probe's state marginal). Every operator is the image of the standard
Wiener law of the source set under the coupling's response (analytic, no fitted endpoint map), and
at every boundary it is the conditional law of the complete continuation and the next complete
information given everything there (successive conditioning at the boundaries). Given everything at
the onset the recall read is `1 - Q 1` at the actual complete information, and almost surely one
where the target is aware at the onset. The record event is the recall read of 12.19.4. Each factor
is computed from the coupling for the world from its boundary on. Supplied steps: none. -/
@[clause "12.19" 3]
theorem result_12_19_3_L775 :
    (type_of% (@recall_product)) ∧ (type_of% (@recall_conditional)) ∧
    (type_of% (@success_aware)) ∧ (type_of% (@history_law)) ∧ (type_of% (@segment_edge)) ∧
    (type_of% (@segment_apply)) ∧ (type_of% (@cut_hit)) ∧ (type_of% (@killed_add_hit)) :=
  ⟨@recall_product, @recall_conditional, @success_aware, @history_law, @segment_edge,
    @segment_apply, @cut_hit, @killed_add_hit⟩

/-- 12.19.5; L775 G13. P: as 12.19.3, the history followed by a first probe `[p, p + ℓ₁]`, a
specified intervening continuation of duration `j` and a second probe of duration `ℓ₂`. H: the
restart's coupling for each segment, both probes and the intervening continuation. C: the chance
that both probes hit is `μ₀ K_ℋ K^hit_cue(ℓ₁) J [1 - Q_cue(ℓ₂) 1]`, and the second recall
conditional on the first is that over `F_ℋ = μ₀ K_ℋ [1 - Q_cue(ℓ₁) 1]` (RC1.5; both sides are zero
when `F_ℋ` is). `K^hit_cue = K_cue - Q_cue` carries the complete information after the first probe
on its hit paths, so the second probe starts from the state the first test left; on every stopped
window each link's change over the test is Equation II's complete drift integrated over the test
on the same paths plus its own innovation's increment (what that test wrote). Supplied steps:
none. -/
@[clause "12.19" 5]
theorem result_12_19_5_L775 :
    (type_of% (@second_recall)) ∧ (type_of% (@test_write)) ∧ (type_of% (@killed_add_hit)) ∧
    (type_of% (@recall_product)) :=
  ⟨@second_recall, @test_write, @killed_add_hit, @recall_product⟩

/-- 12.19.6; L775 G13. P: as 12.19.3, a cue probe and a no-cue comparison probe of the same
window, the latter's program with the cue's external input removed, every writer and native event
running again on its own coupling. H: the restart's couplings for the history, both probes, and for
a no-cue arm its own. C: with `μ_pre = μ₀ K_ℋ` the cue arm's complete preparation and
`F_∅ = μ_pre [1 - Q_∅ 1]` the comparison's awareness probability from it, the cue's contribution
`F_ℋ - F_∅` is the matched no-hit contrast `μ_pre (Q_∅ - Q_cue) 1`, and is positive, zero or
negative exactly as that contrast is (RC1.10). Any no-cue arm, on any ground, whose complete
preparation at the onset has the law `μ_pre` and whose probe coupling has the comparison's
response recalls with probability exactly `F_∅`. No coupling of the two outcomes and no
conditioning on success is used. Supplied steps: none. -/
@[clause "12.19" 6]
theorem result_12_19_6_L775 :
    (type_of% (@cue_contribution)) ∧ (type_of% (@noCue_arm)) ∧ (type_of% (@recall_product)) :=
  ⟨@cue_contribution, @noCue_arm, @recall_product⟩

/-- 12.19.8; L775 G13. P: two complete native experiments on EQUATIONS' mind, on any grounds,
each with an exogenous program and a history of the same number of segments (fixed pairing
durations, their gaps possibly different, the delay measured from the last pairing), the same
complete entering law, and a probe of the same duration with the same coupling response. H: the
restart's coupling for each segment and probe. C: (RC1.7) the change of the recall probability is
`∑_b μ₀ K̃₁ ⋯ K̃_{b-1} (K̃_b - K_b) K_{b+1} ⋯ K_last [1 - Q 1]` over the complete factors; spacing
helps, does nothing or harms exactly as the sum is positive, zero or negative. Every factor is a
complete transition, so loss of activity, continuing learning, native returns and changing gain in
a longer gap are inside it; no smoothness is used. A factor served by the same coupling response
in both histories is the same kernel and its term is zero. Supplied steps: none. -/
@[clause "12.19" 8]
theorem result_12_19_8_L775 :
    (type_of% (@spacing_change)) ∧ (type_of% (@factor_congr)) ∧
    (type_of% (@spacing_term_zero)) ∧ (type_of% (@telescope)) :=
  ⟨@spacing_change, @factor_congr, @spacing_term_zero, @telescope⟩

end
end MindFormal.A775KilledProbe
