import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

/-- A cut retains the complete convolution value as its entering state.
It does not discard the filter's pre-cut history. -/
theorem expConv_restart {ν x a t : ℝ} (T : ℝ → ℝ)
    (ha : IntervalIntegrable T volume 0 a)
    (hat : IntervalIntegrable T volume a (a + t)) :
    expConv ν x T (a+t)=expConv ν (expConv ν x T a) (fun s ↦ T (a+s)) t := by
  have hia := ha.continuousOn_mul
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (ν*s)) (uIcc 0 a))
  have hiat := hat.continuousOn_mul
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (ν*s)) (uIcc a (a+t)))
  have hs := (intervalIntegral.integral_add_adjacent_intervals hia hiat).symm
  have hshift : (∫ s in (0:ℝ)..t,Real.exp (ν*s)*T (a+s))=
      Real.exp (-ν*a)*(∫ s in a..(a+t),Real.exp (ν*s)*T s) := by
    calc
      _=∫ s in (0:ℝ)..t,Real.exp (-ν*a)*(Real.exp (ν*(a+s))*T (a+s)) := by
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        rw [← mul_assoc,← Real.exp_add]
        congr 2
        ring
      _=Real.exp (-ν*a)*(∫ s in (0:ℝ)..t,Real.exp (ν*(a+s))*T (a+s)) := by
        rw [intervalIntegral.integral_const_mul]
      _=_ := by
        rw [intervalIntegral.integral_comp_add_left (fun s : ℝ ↦ Real.exp (ν*s)*T s) a]
        simp only [add_zero]
  simp only [expConv]
  rw [hs,hshift,show -ν*(a+t)=(-ν*a)+(-ν*t) by ring,Real.exp_add]
  ring

end
end MindFormal.A595Carried
