import MindFormal.Tools.StepConvolution

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Page

def rectangle (a d X s : ℝ) : ℝ := stepJump a X s - stepJump (a + d) X s

theorem expConv_sub (ν r r' : ℝ) {f g : ℝ → ℝ} (t : ℝ)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    expConv ν (r - r') (fun s ↦ f s - g s) t = expConv ν r f t - expConv ν r' g t := by
  simp only [expConv]
  rw [show (fun s ↦ Real.exp (ν * s) * (f s - g s)) =
      (fun s ↦ Real.exp (ν * s) * f s - Real.exp (ν * s) * g s) by funext s; ring,
    intervalIntegral.integral_sub (hf.continuousOn_mul (by fun_prop))
      (hg.continuousOn_mul (by fun_prop))]
  ring

theorem position_contrast {lr d : ℝ} (hl : 0 < lr) (hd : 0 < d) (X : ℝ) :
    expConv lr 0 (rectangle (2 * d) d X) (3 * d) - expConv lr 0 (rectangle 0 d X) (3 * d) =
      X * (1 - Real.exp (-lr * d)) * (1 - Real.exp (-2 * lr * d)) := by
  have h3 : 0 ≤ 3 * d := by linarith
  have h2 : 0 ≤ 2 * d := by linarith
  have hex : Real.exp (-lr * (3 * d)) = Real.exp (-lr * d) * Real.exp (-2 * lr * d) := by
    rw [ ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-lr * (3 * d - d)) = Real.exp (-2 * lr * d) := by congr 1; ring
  have he1 : Real.exp (-lr * (3 * d - 2 * d)) = Real.exp (-lr * d) := by congr 1; ring
  have hrect (a : ℝ) : expConv lr 0 (rectangle a d X) (3 * d) =
      expConv lr 0 (stepJump a X) (3 * d) - expConv lr 0 (stepJump (a + d) X) (3 * d) := by
    change expConv lr 0 (fun s ↦ stepJump a X s - stepJump (a + d) X s) (3 * d) = _
    simpa only [sub_self] using
      (expConv_sub lr 0 0 (3 * d) (stepJump_integrable a X 0 (3 * d))
        (stepJump_integrable (a + d) X 0 (3 * d)))
  rw [hrect, hrect]
  rw [expConv_stepJump hl h2 h3, expConv_stepJump hl (by linarith : 0 ≤ 2 * d + d) h3,
    expConv_stepJump hl (by norm_num : (0 : ℝ) ≤ 0) h3,
    expConv_stepJump hl (by linarith : 0 ≤ 0 + d) h3]
  simp only [show 2 * d < 3 * d by linarith, show ¬2 * d + d < 3 * d by linarith,
    show (0 : ℝ) < 3 * d by linarith, show d < 3 * d by linarith, ↓reduceIte,
    zero_add, sub_zero, he1, he2, hex]
  ring

theorem filter_error {lr H r r₀ Er Ex : ℝ} {x x₀ : ℝ → ℝ}
    (hl : 0 < lr) (hH : 0 ≤ H)
    (hx : IntervalIntegrable x volume 0 H) (hx₀ : IntervalIntegrable x₀ volume 0 H)
    (hr : |r - r₀| ≤ Er) (hpath : ∀ s ∈ Icc 0 H, |x s - x₀ s| ≤ Ex) :
    |expConv lr r x H - expConv lr r₀ x₀ H| ≤
      Real.exp (-lr * H) * Er + (1 - Real.exp (-lr * H)) * Ex := by
  have hi := (hx.sub hx₀).continuousOn_mul
    (by fun_prop : ContinuousOn (fun s ↦ Real.exp (-lr * (H - s))) _)
  have hint : |∫ s in (0 : ℝ)..H, Real.exp (-lr * (H - s)) * (x s - x₀ s)| ≤
      (∫ s in (0 : ℝ)..H, Real.exp (-lr * (H - s))) * Ex := by
    apply (intervalIntegral.abs_integral_le_integral_abs hH).trans
    rw [ ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hH hi.abs
      ((by fun_prop : Continuous fun s ↦ Real.exp (-lr * (H - s)) * Ex).intervalIntegrable _ _)
    intro s hs
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hpath s hs) (Real.exp_pos _).le
  have heq : expConv lr r x H - expConv lr r₀ x₀ H =
      Real.exp (-lr * H) * (r - r₀) + lr * (∫ s in (0 : ℝ)..H,
        Real.exp (-lr * (H - s)) * (x s - x₀ s)) := by
    have he : (fun s ↦ Real.exp (-lr * (H - s)) * (x s - x₀ s)) =
        (fun s ↦ Real.exp (-lr * (H - s)) * x s - Real.exp (-lr * (H - s)) * x₀ s) := by
      funext s
      ring
    rw [expConv_eq, expConv_eq, he,
      intervalIntegral.integral_sub (hx.continuousOn_mul (by fun_prop))
        (hx₀.continuousOn_mul (by fun_prop))]
    ring
  rw [heq]
  have h1 := mul_le_mul_of_nonneg_left hr (Real.exp_pos (-lr * H)).le
  have h2 := mul_le_mul_of_nonneg_left hint hl.le
  have hk := expKernel_integral hl H
  calc
    _ ≤ |Real.exp (-lr * H) * (r - r₀)| +
        |lr * (∫ s in (0 : ℝ)..H, Real.exp (-lr * (H - s)) * (x s - x₀ s))| := abs_add_le _ _
    _ ≤ Real.exp (-lr * H) * Er + (1 - Real.exp (-lr * H)) * Ex := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hl]
      nlinarith [mul_le_mul_of_nonneg_right (le_of_eq hk) (by
        have := hpath 0 ⟨le_rfl, hH⟩; linarith [abs_nonneg (x 0 - x₀ 0)] : 0 ≤ Ex)]

end
end MindFormal.A617PaperConsumers
