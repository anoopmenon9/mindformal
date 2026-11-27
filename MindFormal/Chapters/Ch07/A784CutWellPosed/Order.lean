import MindFormal.Chapters.Ch07.A784CutWellPosed.Contract
import MindTag
set_option linter.style.header false

namespace MindFormal.A775KilledProbe
noncomputable section
open MindFormal.A784CutWellPosed

/-- 12.22.4; ORDER L784 (L775's G13 with L784's causal step). P: on a ground with the usual
conditions carrying finitely many independent Brownian sources, two complete native experiments of
the same admitted mind (any finite group on EQUATIONS' mind, activity reflected at zero only, links
and values unbounded), with the same complete entering law `μ₀` (state, both remaining releases,
live pulses); lesson inputs `v₁`, `v₂` (inputs: nonnegative, zero off the sensed contents) of
durations `ℓ₁`, `ℓ₂`, given in the orders 1-2 and 2-1, then the same subsequent program, a delay
`d` and a probe of a member's target at level `α`. H: the restart coupling of each experiment's
own world from time zero, of each lesson's input held, of the subsequent delay and of the probe.
C: each lesson has one complete transition operator `K_j`, the constant-input kernel of its input
over its duration, in either order (the causal step: the law of the complete information is
carried across a segment by its input alone). The end laws are `μ₀K₁K₂` and `μ₀K₂K₁`; for every
learned read `𝒵` the contrast is `ΔE𝒵 = μ₀(K₁K₂ - K₂K₁)𝒵`, and the recall contrast is
`ΔF = μ₀(K₁K₂ - K₂K₁)H_after`, `H_after` the recall probability in the subsequent delay and
probe (RC4.3); each contrast is positive, zero or negative exactly as its scalar evaluation is; all
future tests agree exactly when the signed endpoint measure annihilates them; commuting operators
give a zero contrast for every preparation; at `α ≤ 0` every probe probability is one, so the
recall instrument annihilates every learned-state difference. Supplied steps: none. -/
@[clause "12.22" 4]
theorem result_12_22_4_L775 :
    (type_of% (@lesson_order)) ∧ (type_of% (@constant_step_of_coupling)) :=
  ⟨@lesson_order, @constant_step_of_coupling⟩

end
end MindFormal.A775KilledProbe
