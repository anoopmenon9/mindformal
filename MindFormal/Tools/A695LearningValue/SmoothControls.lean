import MindFormal.Tools.PairedReflection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set

/-- A smooth compact pulse with value one at its declared read time. -/
def smoothPulse (a t : ℝ) : ℝ :=
  Real.smoothTransition (4 * (t-a) + 1) * Real.smoothTransition (1 - 4 * (t-a))

theorem smoothPulse_contDiff (a : ℝ) : ContDiff ℝ 1 (smoothPulse a) := by
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem smoothPulse_bounds (a t : ℝ) : smoothPulse a t ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _)).trans (by
        simpa only [one_mul] using Real.smoothTransition.le_one _)⟩

@[simp] theorem smoothPulse_center (a : ℝ) : smoothPulse a a = 1 := by
  simp [smoothPulse]

theorem smoothPulse_left {a t : ℝ} (ht : t ≤ a - 1 / 4) : smoothPulse a t = 0 := by
  unfold smoothPulse
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

theorem smoothPulse_right {a t : ℝ} (ht : a + 1 / 4 ≤ t) : smoothPulse a t = 0 := by
  unfold smoothPulse
  rw [Real.smoothTransition.zero_of_nonpos (x := 1 - 4*(t-a)) (by linarith),mul_zero]

theorem expConv_contDiff_one {f : ℝ → ℝ} (hf : Continuous f) (ν x₀ : ℝ) :
    ContDiff ℝ 1 (expConv ν x₀ f) := by
  have hd (t : ℝ) := expConv_hasDerivAt_continuous hf ν x₀ t
  have hc : Continuous (expConv ν x₀ f) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t ↦ (hd t).differentiableAt,?_⟩
  have he : deriv (expConv ν x₀ f) = fun t ↦ ν * (f t - expConv ν x₀ f t) :=
    funext fun t ↦ (hd t).deriv
  rw [he]
  exact (hf.sub hc).const_mul ν

end
end MindFormal.A695LearningValue
