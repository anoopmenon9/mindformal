import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set

theorem expConv_nonnegative {ν x₀ t : ℝ} {T : ℝ → ℝ}
    (hν : 0≤ν) (ht : 0≤t) (hx : 0≤x₀)
    (hT : ∀ s ∈ Icc 0 t,0≤T s) : 0≤expConv ν x₀ T t := by
  unfold expConv
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg hx (mul_nonneg hν
    (intervalIntegral.integral_nonneg ht (fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (hT s hs)))))

/-- The target difference is the whole normalized-pool difference. Both
references have the same entering activity; no individual numerator is
mistaken for the target. -/
theorem director_activity_deficit {ν x₀ t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (control hidden deficit : ℝ → ℝ)
    (hc : IntervalIntegrable control volume 0 t)
    (hh : IntervalIntegrable hidden volume 0 t)
    (hd : IntervalIntegrable deficit volume 0 t)
    (hle : ∀ s ∈ Icc 0 t, deficit s ≤ control s - hidden s) :
    ν * (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*deficit s) ≤
      expConv ν x₀ control t - expConv ν x₀ hidden t := by
  have hw : Continuous (fun s : ℝ ↦ Real.exp (-ν*(t-s))) := by fun_prop
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*deficit s) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*(control s-hidden s) :=
    intervalIntegral.integral_mono_on ht
    (hd.continuousOn_mul hw.continuousOn)
    ((hc.sub hh).continuousOn_mul hw.continuousOn)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hle s hs) (Real.exp_pos _).le)
  have hs : (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*(control s-hidden s)) =
      (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*control s) -
        ∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*hidden s := by
    calc
      _ = ∫ s in (0 : ℝ)..t, (Real.exp (-ν*(t-s))*control s-
          Real.exp (-ν*(t-s))*hidden s) := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = _ := intervalIntegral.integral_sub (hc.continuousOn_mul hw.continuousOn)
        (hh.continuousOn_mul hw.continuousOn)
  rw [hs] at hi
  rw [expConv_eq,expConv_eq]
  nlinarith [mul_le_mul_of_nonneg_left hi hν.le]

/-- Strong activity monotonicity and value Lipschitz control apply to the
entire vector bank. Every horizon, value element and signed change stays
inside the norm; a larger activity need not dominate that opposing term. -/
theorem director_score_deficit {V : Type*} [NormedAddCommGroup V]
    (read : ℝ → V → ℝ) {xcontrol xhidden ℓ L D : ℝ} (vc vh : V)
    (hℓ : 0 ≤ ℓ) (hD : D ≤ xcontrol-xhidden)
    (activity : ℓ*(xcontrol-xhidden) ≤ read xcontrol vc-read xhidden vc)
    (value : |read xhidden vc-read xhidden vh| ≤ L*‖vc-vh‖) :
    ℓ*D-L*‖vc-vh‖ ≤ read xcontrol vc-read xhidden vh := by
  have hm := mul_le_mul_of_nonneg_left hD hℓ
  have hv := (abs_le.mp value).1
  linarith

end
end MindFormal.A641Awareness
