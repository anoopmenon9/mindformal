import MindFormal.Tools.A640Standards.MovingTarget

set_option linter.style.header false

namespace MindFormal.A640Standards.MovingTarget
noncomputable section
open Set MeasureTheory CalibrationTransfer

theorem comparison_error {ν χ H εin εsupp u : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (hH : 0 ≤ H) (x0 : ℝ) (T p : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H)
    (hp : AbsolutelyContinuousOnInterval p 0 H)
    (start : |x0 / χ - p 0| ≤ εin)
    (support : ∀ᵐ s ∂volume, s ∈ Icc 0 H → |T s / χ - p s| ≤ εsupp)
    (world : ∀ᵐ s ∂volume, s ∈ Icc 0 H → |deriv p s| ≤ u) :
    |expConv ν x0 T H/χ-p H| ≤
      Real.exp (-ν*H)*εin+(1-Real.exp (-ν*H))*(εsupp+u/ν) := by
  have hpi : IntervalIntegrable p volume 0 H := hp.continuousOn.intervalIntegrable
  have hq := (hT.div_const χ).sub hpi
  have hsupport := weighted_bound hν hH _ hq support
  have hworld := weighted_bound hν hH _ hp.intervalIntegrable_deriv world
  have hfd : |filtered ν H p| ≤ u*(1-Real.exp (-ν*H))/ν := by
    rw [filtered_ac p hp]
    rw [abs_mul,abs_of_pos hν] at hworld
    exact (le_div_iff₀ hν).mpr (by nlinarith only [hworld])
  have hid := error_identity (ν := ν) hχ.ne' x0 T (fun _ ↦ 0) p hT intervalIntegrable_const hpi
  simp only [sub_zero,mul_zero,intervalIntegral.integral_zero,zero_div,add_zero] at hid
  rw [hid]
  have hs : |Real.exp (-ν*H)*(x0/χ-p 0)| ≤ Real.exp (-ν*H)*εin := by
    rw [abs_mul,abs_of_pos (Real.exp_pos (-ν*H))]
    exact mul_le_mul_of_nonneg_left start (Real.exp_pos (-ν*H)).le
  have ht := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hs hsupport)) hfd)
  calc
    _ ≤ Real.exp (-ν*H)*εin+εsupp*(1-Real.exp (-ν*H))+
        u*(1-Real.exp (-ν*H))/ν := ht
    _ = _ := by ring

/-- The actual normal dynamics are compared with a convolution constructed
from their own nonnegative target. The native floor remains in hx. -/
theorem ordinary_tracking {ν χ H εin εsupp u b : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (x w : C(HorizonTime H, ℝ)) (T p : ℝ → ℝ)
    (hx : NormalDynamics hH (some 0) none x w
      (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hT : IntervalIntegrable T volume 0 H) (Tnonneg : ∀ s, 0 ≤ T s)
    (hp : AbsolutelyContinuousOnInterval p 0 H)
    (start : |x ⟨0, le_rfl, hH⟩ / χ - p 0| ≤ εin)
    (support : ∀ᵐ s ∂volume, s ∈ Icc 0 H → |T s / χ - p s| ≤ εsupp)
    (world : ∀ᵐ s ∂volume, s ∈ Icc 0 H → |deriv p s| ≤ u)
    (noise : ∀ t, |w t - w ⟨0, le_rfl, hH⟩| ≤ b) :
    |x ⟨H,hH,le_rfl⟩/χ-p H| ≤ Real.exp (-ν*H)*εin+
      (1-Real.exp (-ν*H))*(εsupp+u/ν)+4*b/χ := by
  let x0 := x ⟨0,le_rfl,hH⟩
  let y := convolutionCurve hH ν x0 T hT
  have hx0 : 0 ≤ x0 := hx.lower_bound 0 rfl _
  obtain ⟨hy⟩ := convolution_dynamics hH ν x0 T hT (some 0) none
    (by
      intro a ha t
      cases Option.some.inj ha
      exact convolutionCurve_nonneg hH hν.le hx0 T hT Tnonneg t)
    (by intro a ha; cases ha)
  have ht := linear_tube (b := b) (d0 := 0) hH hν (some 0) none x y w T T hx hy
    hT hT hb le_rfl (by rw [convolutionCurve_zero]; simp [x0])
    ⟨H,hH,le_rfl⟩ (fun t _ ↦ noise t)
  simp only [sub_self,abs_zero,expConv,mul_zero,intervalIntegral.integral_zero,
    add_zero,zero_add] at ht
  have hr := comparison_error hν hχ hH x0 T p hT hp start support world
  have hn : |x ⟨H,hH,le_rfl⟩/χ-expConv ν x0 T H/χ| ≤ 2*b/χ := by
    rw [← sub_div,abs_div,abs_of_pos hχ]
    exact div_le_div_of_nonneg_right ht hχ.le
  have hsum := (abs_sub_le (x ⟨H,hH,le_rfl⟩/χ) (expConv ν x0 T H/χ) (p H)).trans
    (add_le_add hn hr)
  have hbχ : 0 ≤ b/χ := div_nonneg hb hχ.le
  simp only [mul_div_assoc] at hsum ⊢
  nlinarith

end
end MindFormal.A640Standards.MovingTarget
