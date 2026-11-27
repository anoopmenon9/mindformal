import MindFormal.Tools.A617Choice.SingleChannel
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section

/-- 16.17.4; ORDER L621, the authorized PT1 section 3 finite-algebra
route. For every positive fixed rival pool and equal positive increment,
the three active clipped shares have the exact gain and decrement,
decrement/gain ratio greater than one, and strict decrement advantage.
The decrement magnitude has positive second derivative, so this channel
does not yield diminishing sensitivity on losses. The full cutoff iff
and strict floor-straddling reversal are included, with clipping tested
on both arms. These are complete normalized-field comparisons, not an
assumed 15.7 generator law, a forecast-as-mean identity or a native act.
Any additional short-time mean or response assertion needs its separately
verified generator/trace/covariance/event and finite read holds. No supplied
step or stochastic centering premise is used in this finite algebra. -/
@[clause "16.17" 4]
theorem result_16_17_4_L621 :
    (∀ S g J h : ℝ, 0 < S → 0 < h → 0 ≤ J - h → g ≤ (J - h) / (S + J - h) →
      singleShare S g (J + h) - singleShare S g J = S * h / ((S + J) * (S + J + h)) ∧
      singleShare S g J - singleShare S g (J - h) = S * h / ((S + J) * (S + J - h)) ∧
      (singleShare S g J - singleShare S g (J - h)) /
        (singleShare S g (J + h) - singleShare S g J) = (S + J + h) / (S + J - h) ∧
      1 < (S + J + h) / (S + J - h) ∧
      singleShare S g (J + h) - singleShare S g J <
        singleShare S g J - singleShare S g (J - h)) ∧
    (∀ S P h : ℝ, 0 < S → 0 < P → h < P →
      HasDerivAt (fun z : ℝ ↦ S * z / (P * (P - z))) (S / (P - h) ^ 2) h ∧
      HasDerivAt (fun z : ℝ ↦ S / (P - z) ^ 2) (2 * S / (P - h) ^ 3) h ∧
      0 < 2 * S / (P - h) ^ 3) ∧
    (∀ S g J : ℝ, 0 < S → g < 1 → 0 ≤ J →
      (singleShare S g J = 0 ↔ J ≤ g * S / (1 - g)) ∧
      (0 < singleShare S g J ↔ g * S / (1 - g) < J)) ∧
    (∀ S g J h : ℝ, 0 < S → g < 1 →
      0 < J - h → J < g * S / (1 - g) → g * S / (1 - g) < J + h →
        singleShare S g J - singleShare S g (J - h) = 0 ∧
        0 < singleShare S g (J + h) - singleShare S g J) ∧
    (∀ S g J h : ℝ,
      (singleShare S g J - singleShare S g (J - h) <
        singleShare S g (J + h) - singleShare S g J ↔
          2 * singleShare S g J < singleShare S g (J + h) + singleShare S g (J - h))) :=
  ⟨fun _ _ _ _ ↦ single_channel_active,
    fun _ _ _ ↦ single_channel_loss_curvature,
    fun _ _ _ ↦ single_channel_cutoff,
    fun _ _ _ _ ↦ single_channel_floor_reversal, single_channel_clipped_test⟩

end
end MindFormal.A617Choice
