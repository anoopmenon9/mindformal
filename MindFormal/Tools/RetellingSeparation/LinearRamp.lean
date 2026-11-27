import MindFormal.Tools.DampedHistory
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

def rampResidual (L a c t : ℝ) : ℝ := c/L+(a-c/L)*Real.exp (-L*t)

theorem ramp_convolution {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (a c : ℝ) :
    expConv L 0 (fun u ↦ a+c*u) t = a+c*t-rampResidual L a c t := by
  let m : ℝ → ℝ := fun u ↦ a+c*u-rampResidual L a c u
  have hm0 : m 0 = 0 := by simp [m,rampResidual]
  have hd (u : ℝ) : HasDerivAt m (L*((a+c*u)-m u)) u := by
    have he := (((hasDerivAt_id u).const_mul (-L)).exp).const_mul (a-c/L)
    have hr := ((hasDerivAt_id u).const_mul c).const_add a
    convert hr.sub ((hasDerivAt_const u (c/L)).add he) using 1
    · ext v
      simp only [m,rampResidual,Pi.sub_apply,Pi.add_apply,id_eq]
    · dsimp only [m,rampResidual,id_eq]
      field_simp [hL.ne']
      ring
  have hm : Continuous m := continuous_iff_continuousAt.mpr fun u ↦ (hd u).continuousAt
  have hi : IntervalIntegrable (fun u ↦ L*((a+c*u)-m u)) volume 0 t :=
    ((continuous_const.add (continuous_const.mul continuous_id)).sub hm).const_mul L
      |>.intervalIntegrable _ _
  have he := damped_history_from_origin hL ht m (fun _ ↦ 0) (fun u ↦ a+c*u)
    hm.continuousOn continuous_const.continuousOn rfl
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _) ?_
  · simp only [sub_zero,add_zero,hm0] at he
    exact he.symm
  · intro u hu
    have hdu : ∀ v ∈ uIcc (0:ℝ) u,
        HasDerivAt m (L*((a+c*v)-m v)) v := fun v _ ↦ hd v
    have hiu := hi.mono_set (by
      rw [uIcc_of_le hu.1,uIcc_of_le ht]
      exact Icc_subset_Icc le_rfl hu.2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdu hiu]
    ring

end
end MindFormal.RetellingSeparation
