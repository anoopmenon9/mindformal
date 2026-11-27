import MindFormal.Tools.ReceiptTiming.StableScalar

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory

/-- Scalar variation of constants on a finite interval; endpoint derivatives
are unnecessary. This is used for each diagonal part of the content system. -/
theorem scalar_variation {H : ℝ} (hH : 0≤H) (a b v : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hv : Continuous v)
    (hd : ∀ t ∈ Ioo 0 H,HasDerivAt v (a t*v t+b t) t) :
    v H=Real.exp (∫ s in (0:ℝ)..H,a s)*v 0+
      ∫ t in (0:ℝ)..H,Real.exp ((∫ s in (0:ℝ)..H,a s)-
        (∫ s in (0:ℝ)..t,a s))*b t := by
  let A := fun t : ℝ ↦ ∫ s in (0:ℝ)..t,a s
  have hA (t : ℝ) : HasDerivAt A (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr (fun t ↦ (hA t).continuousAt)
  have hwc : Continuous (fun t ↦ Real.exp (-A t)) :=
    Real.continuous_exp.comp hAc.neg
  have hprod (t : ℝ) (ht : t ∈ Ioo 0 H) :
      HasDerivAt (fun t ↦ Real.exp (-A t)*v t) (Real.exp (-A t)*b t) t := by
    convert (hA t).neg.exp.mul (hd t ht) using 1
    dsimp only [Pi.neg_apply]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hH
    (hwc.mul hv).continuousOn hprod ((hwc.mul hb).intervalIntegrable 0 H)
  have hmain := congrArg (fun x ↦ Real.exp (A H)*x) hi
  have he : Real.exp (A H)*Real.exp (-A H)=1 := by
    rw [← Real.exp_add]; simp
  have h0 : A 0=0 := by simp [A]
  simp only [Pi.mul_apply] at hmain
  rw [h0,neg_zero,Real.exp_zero,one_mul] at hmain
  have hkernel : (∫ t in (0:ℝ)..H,Real.exp (A H-A t)*b t)=
      Real.exp (A H)*(∫ t in (0:ℝ)..H,Real.exp (-A t)*b t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [Real.exp_sub,Real.exp_neg]
    ring
  change v H=Real.exp (A H)*v 0+∫ t in (0:ℝ)..H,Real.exp (A H-A t)*b t
  rw [hkernel]
  linear_combination -hmain-(v H)*he

end
end MindFormal.ReceiptTiming
