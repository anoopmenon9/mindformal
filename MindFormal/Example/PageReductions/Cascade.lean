import MindFormal.Example.PageReductions.ScalarContrast
import MindFormal.Tools.StepConvolution
set_option linter.style.header false

/-! Exact two-rate D4 filtering of the labelled activity reference. -/
namespace MindFormal.PageReductions
noncomputable section
open Set MeasureTheory

/-- The two first-order filters commute in the exact partial-fraction form.
This is proved from their integral equations; no cascade solution is supplied. -/
theorem convolution_cascade {ν rate t : ℝ} (ht : 0 ≤ t) (hne : ν ≠ rate)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t) :
    expConv rate 0 (expConv ν 0 f) t =
      (ν*expConv rate 0 f t-rate*expConv ν 0 f t)/(ν-rate) := by
  let x := expConv ν 0 f
  let y := expConv rate 0 f
  let z := expConv rate 0 x
  have hxe := expConv_integral (ν := ν) (x₀ := 0) ht hf
  have hye := expConv_integral (ν := rate) (x₀ := 0) ht hf
  have hxi : IntervalIntegrable x volume 0 t := hxe.1.continuousOn.intervalIntegrable
  have hze := expConv_integral (ν := rate) (x₀ := 0) ht hxi
  let d := fun s ↦ ν*y s-rate*x s-(ν-rate)*z s
  have hdc : ContinuousOn d (Icc 0 t) := by
    have hx := hxe.1.continuousOn
    have hy := hye.1.continuousOn
    have hz := hze.1.continuousOn
    rw [uIcc_of_le ht] at hx hy hz
    exact ((hy.const_mul ν).sub (hx.const_mul rate)).sub (hz.const_mul (ν-rate))
  let dc : C(Icc (0:ℝ) t, ℝ) := ⟨fun s ↦ d s, hdc.domRestrict⟩
  let D := dc.IccExtend ht
  have hD (s : ℝ) (hs : s ∈ Icc 0 t) : D s = d s :=
    Set.IccExtend_val ht dc ⟨s,hs⟩
  have hd0 : D 0 = 0 := by
    rw [hD 0 ⟨le_rfl, ht⟩]
    simp only [d, x, y, z, expConv_zero, mul_zero, sub_zero]
  have hEq (s : ℝ) (hs : s ∈ Icc 0 t) : D s = D 0 + ∫ r in (0:ℝ)..s, -rate*D r := by
    have hsub : uIcc 0 s ⊆ uIcc 0 t := by
      rw [uIcc_of_le hs.1, uIcc_of_le ht]
      exact Icc_subset_Icc le_rfl hs.2
    have hxs := hxe.2 0 s le_rfl hs.1 hs.2
    have hys := hye.2 0 s le_rfl hs.1 hs.2
    have hzs := hze.2 0 s le_rfl hs.1 hs.2
    simp only [expConv_zero, sub_zero] at hxs hys hzs
    have hiX := ((hf.mono_set hsub).sub (hxi.mono_set hsub)).const_mul ν
    have hiY := ((hf.mono_set hsub).sub
      (hye.1.continuousOn.intervalIntegrable.mono_set hsub)).const_mul rate
    have hiZ := ((hxi.mono_set hsub).sub
      (hze.1.continuousOn.intervalIntegrable.mono_set hsub)).const_mul rate
    have hi : (∫ r in (0:ℝ)..s, -rate*D r) =
        ν*(∫ r in (0:ℝ)..s, rate*(f r-y r))-
          rate*(∫ r in (0:ℝ)..s, ν*(f r-x r))-
          (ν-rate)*(∫ r in (0:ℝ)..s, rate*(x r-z r)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hiY.const_mul ν) (hiX.const_mul rate),
        ← intervalIntegral.integral_sub ((hiY.const_mul ν).sub (hiX.const_mul rate))
          (hiZ.const_mul (ν-rate))]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      dsimp only
      rw [hD r ⟨hr.1, hr.2.trans hs.2⟩]
      dsimp [d]
      ring
    rw [hD s hs, hd0, zero_add, hi]
    change d s = ν*(∫ r in (0:ℝ)..s, rate*(f r-y r))-
      rate*(∫ r in (0:ℝ)..s, ν*(f r-x r))-
      (ν-rate)*(∫ r in (0:ℝ)..s, rate*(x r-z r))
    rw [← hxs, ← hys, ← hzs]
  have hh := contrast_integral_solution ht D.continuous (a := fun _ ↦ -rate)
    continuous_const hEq
  rw [hd0, zero_mul, hD t ⟨ht, le_rfl⟩] at hh
  apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
  dsimp [d, x, y, z] at hh
  linarith

end
end MindFormal.PageReductions
