import MindFormal.Tools.ReceiptTiming.Transport

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory

/-- Variation of constants for integrable deliveries, including receipt
jumps. Only the integral equation is required of the value path. -/
theorem constant_variation {H : ℝ} (hH : 0 ≤ H) (rate : ℝ)
    (v b : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 H))
    (hb : IntervalIntegrable b volume 0 H)
    (heq : ∀ t ∈ Icc 0 H,v t-v 0=∫ s in (0:ℝ)..t,-rate*v s+b s) :
    v H=Real.exp (-rate*H)*v 0+
      ∫ t in (0:ℝ)..H,Real.exp (-rate*(H-t))*b t := by
  let w := fun t : ℝ ↦ Real.exp (rate*t)
  have hwd (t : ℝ) : HasDerivAt w (rate*w t) t := by
    convert (((hasDerivAt_id t).const_mul rate).exp) using 1 <;>
      dsimp [w]; ring
  have hwcd : ContDiff ℝ 1 w := by unfold w; fun_prop
  have hw : AbsolutelyContinuousOnInterval w 0 H :=
    hwcd.contDiffOn.absolutelyContinuousOnInterval
  have hvi : IntervalIntegrable v volume 0 H :=
    hv.intervalIntegrable_of_Icc hH
  have hfi : IntervalIntegrable (fun s ↦ -rate*v s+b s) volume 0 H :=
    (hvi.const_mul (-rate)).add hb
  have hp := weighted_integral_equation w v (fun s ↦ -rate*v s+b s) 0 hw
    hfi continuousOn_const (by
      intro t ht
      simpa only [uIcc_of_le hH,Pi.zero_apply,sub_self,add_zero] using
        heq t (by simpa only [uIcc_of_le hH] using ht))
  have hcancel : (∫ t in (0:ℝ)..H,w t*(-rate*v t+b t)+deriv w t*v t)=
      ∫ t in (0:ℝ)..H,w t*b t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [(hwd t).deriv]
    ring
  rw [hcancel] at hp
  have hz : transportedInnovation w 0 H=0 := by simp [transportedInnovation]
  rw [hz,add_zero] at hp
  have h0 : w 0=1 := by simp [w]
  rw [h0,one_mul] at hp
  have hex : Real.exp (-rate*H)*w H=1 := by
    dsimp [w]
    rw [← Real.exp_add]
    rw [show -rate*H+rate*H=0 by ring,Real.exp_zero]
  have hkernel : (∫ t in (0:ℝ)..H,Real.exp (-rate*(H-t))*b t)=
      Real.exp (-rate*H)*(∫ t in (0:ℝ)..H,w t*b t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [w]
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [hkernel]
  have hh := congrArg (fun z ↦ Real.exp (-rate*H)*z) hp
  linear_combination hh-(v H)*hex

end
end MindFormal.ReceiptTiming
