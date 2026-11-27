import MindFormal.Tools.A617Judgment.EpisodeClippedLog
import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution
set_option linter.style.header false

/-! The exponential activity kernel becomes a constant measure after
z=exp(nu*t). This gives PN3's clipped logarithmic expression. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory

def clippedLogValue (C E D B g v : ℝ) (hv : 1 ≤ v) : ℝ :=
  let W := linearWindow v (C-g*D) (E-g*B) hv
  logPrimitive C E D B g W.hi-logPrimitive C E D B g W.lo

def pulseLogIntegral (C E D B g ν H : ℝ) (hν : 0 ≤ ν) (hH : 0 ≤ H) : ℝ :=
  Real.exp (-ν*H)*clippedLogValue C E D B g (Real.exp (ν*H))
    (Real.one_le_exp_iff.mpr (mul_nonneg hν hH))

theorem convolution_clipped_log {C E D B g ν H : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H) (hD : 0 < D)
    (hden : ∀ z ∈ Icc 1 (Real.exp (ν * H)), 0 < D * z + B) :
    expConv ν 0 (fun t ↦ max ((C+E*Real.exp (-ν*t))/(D+B*Real.exp (-ν*t))-g) 0) H=
      pulseLogIntegral C E D B g ν H hν.le hH := by
  let f := fun z : ℝ ↦ max ((C*z+E)/(D*z+B)-g) 0
  have hf : ContinuousOn f (Icc 1 (Real.exp (ν*H))) :=
    ((((continuous_const.mul continuous_id).add continuous_const).continuousOn.div
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      (fun z hz ↦ ne_of_gt (hden z hz))).sub continuousOn_const).sup continuousOn_const
  have he (t : ℝ) : (C+E*Real.exp (-ν*t))/(D+B*Real.exp (-ν*t))=
      (C*Real.exp (ν*t)+E)/(D*Real.exp (ν*t)+B) := by
    rw [show -ν*t=-(ν*t) by ring,Real.exp_neg]
    field_simp
  have hs := intervalIntegral.integral_comp_mul_deriv'
    (f := fun t : ℝ ↦ Real.exp (ν*t)) (f' := fun t : ℝ ↦ ν*Real.exp (ν*t)) (g := f)
    (a := 0) (b := H)
    (fun t _ ↦ by simpa only [mul_one,mul_comm,id_eq] using ((hasDerivAt_id t).const_mul ν).exp)
    (by fun_prop)
    (hf.mono (by
      rintro z ⟨t,ht,rfl⟩
      rw [uIcc_of_le hH] at ht
      exact ⟨Real.one_le_exp_iff.mpr (mul_nonneg hν.le ht.1),
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hν.le)⟩))
  simp only [mul_zero,Real.exp_zero] at hs
  have hi : ν*(∫ t in (0 : ℝ)..H, Real.exp (ν*t)*
      max ((C+E*Real.exp (-ν*t))/(D+B*Real.exp (-ν*t))-g) 0)=
      ∫ z in (1 : ℝ)..Real.exp (ν*H), f z := by
    rw [← hs,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [Function.comp_def,f]
    rw [he]
    ring
  unfold expConv
  rw [zero_add,hi]
  unfold pulseLogIntegral clippedLogValue
  congr 1
  exact clipped_log_integral (Real.one_le_exp_iff.mpr (mul_nonneg hν.le hH)) hD hden

end
end MindFormal.A617Judgment.Episodes
