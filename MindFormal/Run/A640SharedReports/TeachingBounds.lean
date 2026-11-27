import MindFormal.Run.NativeWriterKernel
import MindFormal.Tools.A641Practice.DoseNoise
import MindFormal.Tools.DeterministicBrownianShift.TwoModeKernel
import MindFormal.Tools.CalibrationTransfer.LinearTube

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory CalibrationTransfer

/-- Integrable adapted coefficients are used path by path. On teaching
intervals mu is the complete nonnegative II damping; elsewhere it is zero.
The full writer f+mu*x includes both writers and every other relation.
The off-interval bill is undiscounted. No successful learned row is assumed. -/
theorem teaching_lower {H winf b:ℝ} (hH:0 ≤ H)
    (x ξ:C(HorizonTime H,ℝ)) (f mu off:ℝ→ℝ)
    (hx:NormalDynamics hH none none x ξ f)
    (hm:IntervalIntegrable mu volume 0 H) (ho:IntervalIntegrable off volume 0 H)
    (hm0:∀ s∈Icc 0 H,0 ≤ mu s) (ho0:∀ s∈Icc 0 H,0 ≤ off s)
    (forcing:∀ s:HorizonTime H,mu s*winf-off s ≤ f s+mu s*x s)
    (noise:∀ s:HorizonTime H,|ξ s-ξ ⟨0,le_rfl,hH⟩| ≤ b) :
    winf-(winf-x ⟨0,le_rfl,hH⟩)*Real.exp (-(∫ s in (0:ℝ)..H,mu s))-
      (2*b+∫ s in (0:ℝ)..H,off s) ≤ x ⟨H,hH,le_rfl⟩ := by
  let X:=x.IccExtend hH
  let Xi:=fun s ↦ ξ.IccExtend hH s-ξ ⟨0,le_rfl,hH⟩
  let F:=fun s ↦ f s+mu s*X s
  have hF:IntervalIntegrable F volume 0 H := hx.integrable.add
    (hm.mul_continuousOn (by fun_prop))
  have he:=linear_variation_kernel hH X Xi mu F hm hF (by fun_prop) (by fun_prop) (by
    intro s hs
    let t:HorizonTime H:=⟨s,hs⟩
    have he:=hx.equation t
    rw [hx.lower_absent rfl,hx.upper_absent rfl] at he
    simp only [ContinuousMap.zero_apply,sub_self,add_zero] at he
    change X s=x ⟨0,le_rfl,hH⟩+(∫ u in (0:ℝ)..s,F u-mu u*X u)+Xi s
    rw [show (fun u ↦ F u-mu u*X u)=f from funext (fun u ↦ by dsimp [F];ring)]
    have hxs:X s=x t := Set.IccExtend_val hH x t
    have hws:Xi s=ξ t-ξ ⟨0,le_rfl,hH⟩ := by
      dsimp only [Xi]
      rw [show ξ.IccExtend hH s=ξ t from Set.IccExtend_val hH ξ t]
    rw [hxs,hws]
    exact he)
  have hn:=A641Practice.dose_noise_bound hH hm (by fun_prop : Continuous Xi) hm0 (by
    intro s hs
    simpa only [Xi,ContinuousMap.coe_IccExtend,Set.IccExtend_val hH ξ ⟨s,hs⟩] using noise ⟨s,hs⟩)
  have hlow: (∫ s in (0:ℝ)..H,doseKernel mu H s*(mu s*winf-off s)) ≤ 
      ∫ s in (0:ℝ)..H,doseKernel mu H s*F s := by
    apply intervalIntegral.integral_mono_on hH
      (((hm.mul_const winf).sub ho).continuousOn_mul (doseKernel_continuousOn hm))
      (hF.continuousOn_mul (doseKernel_continuousOn hm))
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (doseKernel_pos _ _ _).le
    simpa only [F,X,ContinuousMap.coe_IccExtend,Set.IccExtend_val hH x ⟨s,hs⟩] using forcing ⟨s,hs⟩
  have hoff: (∫ s in (0:ℝ)..H,doseKernel mu H s*off s) ≤ ∫ s in (0:ℝ)..H,off s := by
    apply intervalIntegral.integral_mono_on hH
      (ho.continuousOn_mul (doseKernel_continuousOn hm)) ho
    intro s hs
    exact mul_le_of_le_one_left (ho0 s hs)
      (DeterministicBrownianShift.nonnegative_kernel_le_one hm hs hm0)
  have hsplit: (∫ s in (0:ℝ)..H,doseKernel mu H s*(mu s*winf-off s))=
      winf*(1-doseRetention mu H)-(∫ s in (0:ℝ)..H,doseKernel mu H s*off s) := by
    simp_rw [mul_sub,← mul_assoc]
    rw [intervalIntegral.integral_sub ((doseKernel_loss_integrable hm).mul_const _)
      (ho.continuousOn_mul (doseKernel_continuousOn hm)),intervalIntegral.integral_mul_const,
      doseKernel_loss_mass hm]
    ring
  rw [hsplit] at hlow
  have hN: -2*b ≤ Xi H-∫ s in (0:ℝ)..H,doseKernel mu H s*mu s*Xi s := by linarith [(abs_le.mp hn).1]
  simp only [X,ContinuousMap.coe_IccExtend,Set.IccExtend_val hH x ⟨H,hH,le_rfl⟩] at he
  dsimp only [doseRetention] at he hlow
  linarith

end
end MindFormal.A640SharedReports
