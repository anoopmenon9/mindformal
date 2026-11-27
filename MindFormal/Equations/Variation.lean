import MindFormal.Equations.HoldingLearning
import MindFormal.Equations.Wear
import MindFormal.Equations.Depth
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory

/-- 05.26 HW2, 05.25: variation of constants for a complete reference writer
W'=F-μW on a finite interval, with an accumulated loss V'=μ and V(0)=0.
The forcing retains both writers and every predictor. Derivatives at every
point and an integrable weighted forcing are explicit; stochastic integrals
and merely almost-everywhere derivatives are outside this statement. -/
theorem writer_variation {H : ℝ} (hH : 0 ≤ H) (W F μ V : ℝ → ℝ)
    (hW : ∀ t ∈ Set.Icc 0 H, HasDerivAt W (F t - μ t * W t) t)
    (hV : ∀ t ∈ Set.Icc 0 H, HasDerivAt V (μ t) t) (hV0 : V 0 = 0)
    (hint : IntervalIntegrable (fun t ↦ Real.exp (V t) * F t) volume 0 H) :
    W H = Real.exp (-V H) * (W 0 + ∫ t in (0 : ℝ)..H, Real.exp (V t) * F t) := by
  have hd : ∀ t ∈ Set.uIcc 0 H,
      HasDerivAt (fun s ↦ Real.exp (V s) * W s) (Real.exp (V t) * F t) t := by
    intro t ht
    rw [Set.uIcc_of_le hH] at ht
    convert (hV t ht).exp.mul (hW t ht) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [hV0, Real.exp_zero, one_mul] at hi
  rw [hi]
  have he : Real.exp (-V H) * Real.exp (V H) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    W H = 1 * W H := by ring
    _ = (Real.exp (-V H) * Real.exp (V H)) * W H := by rw [he]
    _ = _ := by ring

end
end MindFormal
