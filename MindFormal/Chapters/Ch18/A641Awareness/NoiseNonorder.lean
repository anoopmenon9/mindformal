import MindTag
import MindFormal.Example.A641Awareness.NoiseNonorder

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Fix the complete entering preparation, original Brownian sources,
all admitted primitives and returned world. On the native bounded-transform
family, a small and a large positive innovation loading each have strictly
higher actual endpoint awareness probability than the intermediate loading.
Thus neither loading direction orders that probability. Nonconstant gain,
the two unequal-rate III elements, every writer and both native clocks
remain active. The bar is the instance's actual positive awareness bar. -/
@[clause "23.6" 63]
theorem result_23_6_63_L645 {Ω : Type*} [MeasurableSpace Ω]
    (P : ZeroTargets.Parameters) (G : EquationGround Ω ZeroTargets.Coord)
    (hG : CompletedEquationGround G) (v : Fin 2 → ℝ) (H : ℝ≥0)
    (hH : 0<H) (hbar : 0<P.awareness) :
    ∃ (small large : ℝ) (hs : 0<small) (hl : 0<large),small<1 ∧ 1<large ∧
      ZeroTargets.awareProbability (ZeroTargets.withNoise P 1 (by norm_num)) G hG
        (ZeroTargets.prepared P H) v H<
      ZeroTargets.awareProbability (ZeroTargets.withNoise P small hs) G hG
        (ZeroTargets.prepared P H) v H ∧
      ZeroTargets.awareProbability (ZeroTargets.withNoise P 1 (by norm_num)) G hG
        (ZeroTargets.prepared P H) v H<
      ZeroTargets.awareProbability (ZeroTargets.withNoise P large hl) G hG
        (ZeroTargets.prepared P H) v H :=
  ZeroTargets.loading_probability_nonorder P G hG v H hH hbar

end
end MindFormal.A641Awareness
