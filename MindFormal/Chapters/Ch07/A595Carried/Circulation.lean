import MindFormal.Tools.A595Carried.Circulation
import MindTag

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

/-- 12.24.4. P: an explicitly specified constant-pattern affine comparison,
with M=1, beta=1/2, receiver activity 1/4, activities (1/4,1/2), presences
(1/2,1/4), and receiver drive zero. H: none; no native trajectory or averaged
closure is asserted or supplied. C: its full two-term II field is the stated
field, the Euclidean one-form has period 3/32 on a closed rectangle, yet the
positive quadratic distance in metric diag(1/2,2), centered at its equilibrium,
strictly decreases away from that equilibrium. Thus nonzero circulation does
not exclude a decreasing measure. This constant-pattern comparison is the
named comparison corner, not a prescribed path of the noisy mind. Supplied
proof steps: none. -/
@[clause "12.24" 4]
theorem result_12_24_4_L598 :
    (∀ z : ℝ × ℝ, circulatingField z =
      ((1/2)*(1/2)*(0-((1/4)*z.1+(1/2)*z.2)) +
          (1/2)*(1/4)*((1/2)-z.1),
        (1/2)*(1/4)*(0-((1/4)*z.1+(1/2)*z.2)) +
          (1/2)*(1/4)*((1/4)-z.2))) ∧
    ((∫ s in (0 : ℝ)..1, (circulatingField (s,0)).1) +
      (∫ s in (0 : ℝ)..1, (circulatingField (1,s)).2) -
      (∫ s in (0 : ℝ)..1, (circulatingField (s,1)).1) -
      (∫ s in (0 : ℝ)..1, (circulatingField (0,s)).2) = 3/32) ∧
    (3/32 : ℝ) ≠ 0 ∧ circulatingField (1/4,1/8) = 0 ∧
    (∀ z : ℝ × ℝ, z ≠ (1 / 4, 1 / 8) → 0 < circulatingDistance z) ∧
    (∀ (z : ℝ → ℝ × ℝ) t,
      HasDerivAt z (circulatingField (z t)) t →
      HasDerivAt (fun s ↦ circulatingDistance (z s))
        (-((1/16)*((z t).1-1/4)^2 + (1/4)*((z t).2-1/8)^2 +
          (1/2)*((1/4)*((z t).1-1/4)+(1/2)*((z t).2-1/8))^2)) t ∧
      ((z t) ≠ (1 / 4, 1 / 8) →
        deriv (fun s ↦ circulatingDistance (z s)) t < 0)) := by
  refine ⟨fun z ↦ ?_, circulating_period, by norm_num, ?_, ?_, ?_⟩
  · apply Prod.ext <;> dsimp [circulatingField] <;> ring
  · norm_num [circulatingField]
  · intro z hz
    unfold circulatingDistance
    have hs := circulating_strict hz
    by_contra h
    have hz0 : z.1 = 1/4 ∧ z.2 = 1/8 := by
      constructor <;> nlinarith [sq_nonneg (z.1-1/4),sq_nonneg (z.2-1/8)]
    exact hz (Prod.ext hz0.1 hz0.2)
  · intro z t hz
    have hd := circulating_descent hz
    exact ⟨hd, fun hn ↦ by rw [hd.deriv]; exact neg_neg_of_pos (circulating_strict hn)⟩

end
end MindFormal.A595Carried
