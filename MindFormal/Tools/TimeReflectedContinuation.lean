import MindFormal.Tools.MeasurableReflectedODE
import MindFormal.Tools.ReflectedContinuation
set_option linter.style.header false

/-!
02.12, measurable-time fixed-mode continuation, ordinary floors only.
Verified global linear growth is sufficient here. The complete I--III drift
requires its separate activity/trace then learned-coordinate estimates; C1's
growth of individual functions is not silently promoted to this hypothesis.
Native switching, causal-world gluing, D4 and both II writers remain B0's
application obligations. Constant additive amplitudes are the stochastic scope.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

/-- 02.12. On H>=0, finite coordinates, any floor mask, start and
continuous driver/candidate, two time-dependent drifts integrable along every
continuous candidate have equal reflected Picard images when they agree
along this candidate at every time. This transports bounded cutoff solutions
to the original equation and adds no equality of solutions as a premise. -/
theorem timeReflectedPicard_congr_drift {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b c : ℝ → (I → ℝ) → (I → ℝ))
    (hb : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    (hc : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ c t (x.IccExtend hH t)) volume 0 H)
    (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ))
    (he : ∀ t : HorizonTime H, b t (x t) = c t (x t)) :
    timeReflectedPicard hH reflect b hb start w x =
      timeReflectedPicard hH reflect c hc start w x := by
  apply congrArg (productReflection reflect)
  apply ContinuousMap.ext
  intro t
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), b s (x.IccExtend hH s)) =
      ∫ s in (0 : ℝ)..(t : ℝ), c s (x.IccExtend hH s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    let s' : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
    change b s (x.IccExtend hH s) = c s (x.IccExtend hH s)
    rw [show x.IccExtend hH s = x s' from Set.IccExtend_val hH x s']
    exact he s'
  change start + (∫ s in (0 : ℝ)..(t : ℝ), b s (x.IccExtend hH s)) + w t =
    start + (∫ s in (0 : ℝ)..(t : ℝ), c s (x.IccExtend hH s)) + w t
  rw [hint]

end
end MindFormal
