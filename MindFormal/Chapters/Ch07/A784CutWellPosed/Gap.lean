import MindFormal.Run.A784CutWellPosed.Best
import MindTag
set_option linter.style.header false

namespace MindFormal.A775KilledProbe
noncomputable section
open MindFormal.A784CutWellPosed MindFormal.A784CutWellPosed.Spacing

/-- 12.19.9; ORDER L788 (L775's G13 with L784's causal step). P: on a ground with the usual
conditions carrying finitely many independent Brownian sources, a complete native experiment of an
admitted mind (any finite group on EQUATIONS' mind, activity reflected at zero only, links and
values unbounded) with complete entering law `μ₀`, and a spacing history: chronological segments
holding admissible constant inputs (pairings, gaps, the delay last), then the cue-only probe of a
member's target at level `α` for `ℓ_test`; the restart coupling of the experiment's own world from
time zero, of each segment's input held and of the probe. Each input's complete transitions `K(e)`
are the laws of the runs from the physical complete informations, so they form a transition family
on the physical states (identity at zero, the semigroup law), whose generator `G` is its strong
generator on bounded reads of the physical states. H, as printed: the continuation functions lie
in the domains of the required generators and derivatives (at each gap position the continuation
function and its generator image, and the earlier gap positions' continuations of the inserted
products; for the mixed responses also those of the twice-inserted products). C: the recall
probability is the product `F = μ₀K₁⋯K_last H_test` (RC1.3), `H_test = 1 - Q_cue 1`; for every
competitor the exact change is the telescoped sum (RC1.7), so a gap vector is best exactly when
every competitor's sum is at most zero; each coordinate derivative is the once-inserted product,
each second coordinate derivative the twice-inserted product, with the one-sided derivative at a
boundary gap; for a common gap `ℓ` and delay `d`, `∂_ℓF = J`, `J(ℓ,d)` the sum over gap positions
of the product with that factor replaced by `K_gap(ℓ)G_gap`; a best allowed gap exists exactly
when some allowed `ℓ* > 0` has `∫_{ℓ*}^{ℓ} J(z,d) dz ≤ 0` for every allowed `ℓ`; at an interior
best gap `J = 0`; a zero of `J` with `∂_ℓJ < 0` is a strict local maximum; `∂_ℓJ` inserts
generators at both gap positions (twice at one), `∂_dJ` inserts `G_gap` and also `G_delay` at the
delay factor; on a differentiable branch `ℓ*(d)` of zeros with `∂_ℓJ < 0`,
`dℓ*/dd = -∂_dJ/∂_ℓJ`, so the best gap grows, holds or shrinks as the complete mixed response
`∂_dJ` is positive, zero or negative. Extra statements: `J` integrable between allowed gaps (the
printed integral); the twice-inserted products continuous in the free durations near the point
(the mixed responses and the motion). Supplied steps: none. -/
@[clause "12.19" 9]
theorem result_12_19_9_L775 :
    (type_of% (@recall_value)) ∧ (type_of% (@entering_onP)) ∧ (type_of% (@probeRead_bounded)) ∧
    (type_of% (@pointRun_law)) ∧ (type_of% (@several_best)) ∧ (type_of% (@value_deriv)) ∧
    (type_of% (@ins1_deriv)) ∧ (type_of% (@placed_hasDerivWithinAt)) ∧ (type_of% (@gap_dF)) ∧
    (type_of% (@gap_best)) ∧ (type_of% (@gap_dJ_dℓ)) ∧ (type_of% (@gap_dJ_dd)) ∧
    (type_of% (@gap_motion)) :=
  ⟨@recall_value, @entering_onP, @probeRead_bounded, @pointRun_law, @several_best, @value_deriv,
    @ins1_deriv, @placed_hasDerivWithinAt, @gap_dF, @gap_best, @gap_dJ_dℓ, @gap_dJ_dd,
    @gap_motion⟩

end
end MindFormal.A775KilledProbe
