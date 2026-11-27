import MindFormal.Tools.CalibrationTransfer.Reference
import MindFormal.Tools.DampedHistory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

set_option linter.style.header false

namespace MindFormal.A640Standards.MovingTarget
noncomputable section
open Set MeasureTheory CalibrationTransfer

def filtered (ν H : ℝ) (p : ℝ → ℝ) : ℝ :=
  p H-Real.exp (-ν*H)*p 0-ν*∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*p s

/-- The by-parts expression retains the Stieltjes contribution. For an
absolutely continuous world it is the discounted integral of its derivative. -/
theorem filtered_ac {ν H : ℝ} (p : ℝ → ℝ)
    (hp : AbsolutelyContinuousOnInterval p 0 H) :
    filtered ν H p = ∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*deriv p s := by
  let k := fun s : ℝ ↦ Real.exp (-ν*(H-s))
  have hk : ContDiff ℝ 1 k := by dsimp [k]; fun_prop
  have hd (s : ℝ) : deriv k s=ν*k s := by
    have h : HasDerivAt k (ν*k s) s := by
      convert (((hasDerivAt_id s).const_sub H).const_mul (-ν)).exp using 1
      · rfl
      · dsimp [k]; ring
    exact h.deriv
  have he := hk.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hp
  simp only [hd] at he
  rw [show (fun s ↦ ν*k s*p s)=(fun s ↦ ν*(k s*p s)) by funext s; ring,
    intervalIntegral.integral_const_mul] at he
  simpa only [filtered,k,sub_self,mul_zero,Real.exp_zero,one_mul,sub_zero] using he.symm

/-- A sharp discounted integral bound, allowing derivative bounds only
almost everywhere. This does not require the target to be exogenous. -/
theorem weighted_bound {ν H b : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (hb : ∀ᵐ s ∂volume, s ∈ Icc 0 H → |f s| ≤ b) :
    |ν*∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*f s| ≤ b*(1-Real.exp (-ν*H)) := by
  have hk : Continuous (fun s : ℝ ↦ Real.exp (-ν*(H-s))) := by fun_prop
  have hi := hf.continuousOn_mul hk.continuousOn
  have hm : (∫ s in (0 : ℝ)..H, |Real.exp (-ν*(H-s))*f s|) ≤
      ∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*b := by
    apply intervalIntegral.integral_mono_ae_restrict hH hi.abs
      ((hk.mul continuous_const).intervalIntegrable _ _)
    filter_upwards [ae_restrict_of_ae hb,ae_restrict_mem measurableSet_Icc] with s hs hmem
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hs hmem) (Real.exp_pos _).le
  have hv := expKernel_integral hν H
  rw [intervalIntegral.integral_mul_const] at hm
  rw [abs_mul,abs_of_pos hν]
  have ha := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun s ↦
    Real.exp (-ν*(H-s))*f s) hH
  have ht := mul_le_mul_of_nonneg_left (ha.trans hm) hν.le
  calc
    _ ≤ ν*((∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s)))*b) := ht
    _ = _ := by rw [← mul_assoc,hv]; ring

/-- Exact moving-error decomposition, retaining the original continuous
innovation and normal push together in A. It holds before any noise bill. -/
theorem error_identity {ν χ H : ℝ} (hχ : χ ≠ 0)
    (x0 : ℝ) (T A p : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (hA : IntervalIntegrable A volume 0 H)
    (hp : IntervalIntegrable p volume 0 H) :
    (expConv ν x0 (fun s ↦ T s-A s) H+A H)/χ-p H =
      Real.exp (-ν*H)*(x0/χ-p 0)+
      ν*(∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*(T s/χ-p s))-
      filtered ν H p+(A H-ν*∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*A s)/χ := by
  have hk : Continuous (fun s : ℝ ↦ Real.exp (-ν*(H-s))) := by fun_prop
  have hTi := hT.continuousOn_mul hk.continuousOn
  have hAi := hA.continuousOn_mul hk.continuousOn
  have hpi := hp.continuousOn_mul hk.continuousOn
  rw [expConv_eq]
  simp_rw [show ∀ s, Real.exp (-ν*(H-s))*(T s-A s)=
      Real.exp (-ν*(H-s))*T s-Real.exp (-ν*(H-s))*A s by intro s; ring,
    show ∀ s, Real.exp (-ν*(H-s))*(T s/χ-p s)=
      Real.exp (-ν*(H-s))*T s/χ-Real.exp (-ν*(H-s))*p s by intro s; ring]
  rw [intervalIntegral.integral_sub hTi hAi,
    intervalIntegral.integral_sub (hTi.div_const χ) hpi,intervalIntegral.integral_div]
  unfold filtered
  field_simp
  ring

/-- A target jump changes the error by its negative at a continuous
physical activity. This is why the Stieltjes term cannot be dropped. -/
theorem jump {x left right : ℝ} : (x-right)-(x-left)= -(right-left) := by ring

end
end MindFormal.A640Standards.MovingTarget
