import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory

/-- A signed coordinate comparison. The innovation bound is on its original
path; no Brownian replacement or independence is used. -/
theorem scalar_comparison (z y f M : ℝ → ℝ) {H K δ b : ℝ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hz : Continuous z) (hy : Continuous y)
    (hf : ∀ t ∈ Icc 0 H, IntervalIntegrable f volume 0 t)
    (hinc : ∀ t ∈ Icc 0 H,
      z t-y t = (z 0-y 0)+(∫ s in (0:ℝ)..t, f s)+M t)
    (hM : ∀ t ∈ Icc 0 H, |M t| ≤ b)
    (hbound : ∀ t ∈ Icc 0 H, |f t| ≤ K*|z t-y t|+δ) :
    ∀ t ∈ Icc 0 H, |z t-y t| ≤ (|z 0-y 0|+b+δ*H)*Real.exp (K*t) := by
  have hφ : Continuous (fun t ↦ |z t-y t|) := (hz.sub hy).abs
  apply le_mul_exp_of_le_add_integral hK hφ (fun _ ↦ abs_nonneg _)
  intro t ht
  have hi : |∫ s in (0:ℝ)..t, f s| ≤ ∫ s in (0:ℝ)..t, K*|z s-y s|+δ := by
    have hn : |∫ s in (0:ℝ)..t, f s| ≤ ∫ s in (0:ℝ)..t, |f s| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := f) ht.1)
    refine hn.trans ?_
    apply intervalIntegral.integral_mono_on ht.1 (hf t ht).norm
      (((hφ.const_mul K).add continuous_const).intervalIntegrable _ _)
    exact fun s hs ↦ by
      simpa only [Real.norm_eq_abs,Pi.add_apply] using hbound s ⟨hs.1,hs.2.trans ht.2⟩
  rw [intervalIntegral.integral_add
    ((hφ.const_mul K).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul] at hi
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  have hab := abs_add_le (z 0-y 0) (∫ s in (0:ℝ)..t, f s)
  have ht' := mul_le_mul_of_nonneg_left ht.2 hδ
  rw [hinc t ht]
  exact (abs_add_le _ _).trans (by linarith [hM t ht])

end
end MindFormal.CashDirect
