import MindFormal.Tools.ReceiptTiming.ConstantVariation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory

/-- A stable signed linear equation driven by its original continuous
primitive. The primitive is subtracted before variation of constants; no
derivative of the innovation, artificial reflection, or mean-zero premise
is introduced. The deliberately loose bound is uniform in time. -/
theorem stable_integral_bound {H ν A b : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (e w f : ℝ → ℝ)
    (he : ContinuousOn e (Icc 0 H)) (hw : ContinuousOn w (Icc 0 H))
    (hf : IntervalIntegrable f volume 0 H)
    (hzero : e 0=w 0)
    (heq : ∀ t ∈ Icc 0 H,e t-e 0=
      (∫ s in (0:ℝ)..t,-ν*e s+f s)+(w t-w 0))
    (hforce : ∀ t ∈ Ioo 0 H,|f t| ≤ A)
    (hnoise : ∀ t ∈ Icc 0 H,|w t| ≤ b) :
    |e H| ≤ H*(A+ν*b)+b := by
  let y := fun t ↦ e t-w t
  let g := fun t ↦ f t-ν*w t
  have hy : ContinuousOn y (Icc 0 H) := he.sub hw
  have hg : IntervalIntegrable g volume 0 H := hf.sub
    ((hw.intervalIntegrable_of_Icc hH).const_mul ν)
  have hy0 : y 0=0 := sub_eq_zero.mpr hzero
  have hyq : ∀ t ∈ Icc 0 H,y t-y 0=∫ s in (0:ℝ)..t,-ν*y s+g s := by
    intro t ht
    have hi := heq t ht
    have hh : (∫ s in (0:ℝ)..t,-ν*y s+g s)=∫ s in (0:ℝ)..t,-ν*e s+f s := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [y,g]
      ring
    rw [hh]
    dsimp [y]
    linarith
  have hv := ReceiptTiming.constant_variation hH ν y g hy hg hyq
  rw [hy0,mul_zero,zero_add] at hv
  have hkernel (t : ℝ) (ht : t ∈ Icc 0 H) :
      0 ≤ Real.exp (-ν*(H-t)) ∧ Real.exp (-ν*(H-t)) ≤ 1 := by
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (sub_nonneg.mpr ht.2))⟩
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 H) : |g t| ≤ A+ν*b := by
    calc
      _ ≤ |f t|+|ν*w t| := abs_sub _ _
      _ ≤ A+ν*b := by
        rw [abs_mul,abs_of_nonneg hν]
        exact add_le_add (hforce t ht)
          (mul_le_mul_of_nonneg_left (hnoise t ⟨ht.1.le,ht.2.le⟩) hν)
  have hyb : |y H| ≤ H*(A+ν*b) := by
    rw [hv]
    calc
      _ ≤ ∫ t in (0:ℝ)..H,|Real.exp (-ν*(H-t))*g t| :=
        intervalIntegral.abs_integral_le_integral_abs hH
      _ ≤ ∫ _t in (0:ℝ)..H,A+ν*b := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hH
          ((hg.continuousOn_mul (by fun_prop)).norm) intervalIntegrable_const
        intro t ht
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
        have hkt := hkernel t ⟨ht.1.le,ht.2.le⟩
        exact (mul_le_mul_of_nonneg_left (hbound t ht) hkt.1).trans
          (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
            hkt.2 (by positivity : 0 ≤ A+ν*b)))
      _ = _ := by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  calc
    |e H| = |y H+w H| := by congr 1; dsimp [y]; ring
    _ ≤ |y H|+|w H| := abs_add_le _ _
    _ ≤ _ := add_le_add hyb (hnoise H ⟨hH,le_rfl⟩)

end
end MindFormal.A617Market
