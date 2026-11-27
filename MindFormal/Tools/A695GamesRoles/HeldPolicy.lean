import MindFormal.Tools.A695GamesRoles.Prediction
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory

/-- A common time-varying cue/pool drive passes through the same I filter
in both prediction ports. -/
theorem expConv_scale (ν J p : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    expConv ν (p*J) (fun s ↦ p*F s) t = p*expConv ν J F t := by
  unfold expConv
  have hi : (∫ s in (0:ℝ)..t, Real.exp (ν*s)*(p*F s)) =
      p*(∫ s in (0:ℝ)..t, Real.exp (ν*s)*F s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [hi]
  ring

theorem held_prediction_ratio (ν g p J : ℝ) (F : ℝ → ℝ) (t : ℝ)
    (positive : 0 < expConv ν J F t) :
    let y := expConv ν (p*J) (fun s ↦ p*F s) t-g
    let r := expConv ν ((1-p)*J) (fun s ↦ (1-p)*F s) t-g
    (y+g)/(y+r+2*g)=p := by
  dsimp only
  rw [expConv_scale,expConv_scale]
  have hd : p*expConv ν J F t-g+((1-p)*expConv ν J F t-g)+2*g = expConv ν J F t := by ring
  rw [hd]
  field_simp
  ring

/-- The two baseline offsets are included explicitly. The sign depends on
the prediction threshold, while the actual full normalization pool remains
a separate common positive denominator. -/
theorem held_policy_raw_gap (reward cost safe g υ base y r : ℝ)
    (hJ : y+r+2*g ≠ 0) :
    (base+υ*g*(reward-cost)+υ*(reward*y-cost*r))-
      (base+2*υ*g*safe+υ*safe*(y+r)) =
        υ*(y+r+2*g)*payoffGap reward cost safe ((y+g)/(y+r+2*g)) := by
  have hc : (y+g)/(y+r+2*g)*(y+r+2*g) = y+g := div_mul_cancel₀ _ hJ
  unfold payoffGap
  calc
    _ = υ*((reward+cost)*(y+g)-(cost+safe)*(y+r+2*g)) := by ring
    _ = υ*((reward+cost)*((y+g)/(y+r+2*g)*(y+r+2*g))-(cost+safe)*(y+r+2*g)) := by rw [hc]
    _ = _ := by ring

theorem expConv_add_target {ν : ℝ} (hν : 0 < ν) (x δ : ℝ) (F : ℝ → ℝ) (t : ℝ)
    (hi : IntervalIntegrable F volume 0 t) :
    expConv ν x (fun s ↦ F s+δ) t = expConv ν x F t+δ*(1-Real.exp (-ν*t)) := by
  rw [expConv_eq,expConv_eq]
  have he : (∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))*(F s+δ)) =
      (∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))*F s)+
        δ*(∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))) := by
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add (hi.continuousOn_mul (by fun_prop))
      ((by fun_prop : Continuous fun s ↦ Real.exp (-ν*(t-s))*δ).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const]
    ring
  rw [he]
  have hk := expKernel_integral hν t
  rw [← hk]
  ring

/-- Equal below-bar starts with a common rate strictly separate after any
positive time if the favored target has a uniform positive complete gap.
This permits arbitrary time variation in the full common pool. -/
theorem held_activity_strict {ν δ t x : ℝ} {favored rival : ℝ → ℝ}
    (hν : 0 < ν) (hδ : 0 < δ) (ht : 0 < t)
    (hf : IntervalIntegrable favored volume 0 t) (hr : IntervalIntegrable rival volume 0 t)
    (gap : ∀ s ∈ Icc 0 t, rival s+δ ≤ favored s) :
    expConv ν x rival t < expConv ν x favored t := by
  have hm := expConv_mono hν ht.le (le_refl x)
    (hr.add (intervalIntegrable_const)) hf gap
  rw [expConv_add_target hν x δ rival t hr] at hm
  have he : Real.exp (-ν*t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  nlinarith

end
end MindFormal.A695GamesRoles
