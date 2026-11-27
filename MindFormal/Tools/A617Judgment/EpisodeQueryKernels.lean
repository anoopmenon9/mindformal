import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.LikelihoodCalculus.Pulse
set_option linter.style.header false

/-! The three exponential convolution tails in N4's finite Picard remainder. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory

def firstTail (ν t : ℝ) : ℝ := 1-Real.exp (-ν*t)
def secondTail (ν t : ℝ) : ℝ := 1-Real.exp (-ν*t)*(1+ν*t)
def thirdTail (ν t : ℝ) : ℝ := 1-Real.exp (-ν*t)*(1+ν*t+(ν*t)^2/2)

theorem firstTail_nonneg {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    0 ≤ firstTail ν t := by
  unfold firstTail
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))

theorem firstTail_le_one (ν t : ℝ) : firstTail ν t ≤ 1 := by
  unfold firstTail
  linarith [Real.exp_pos (-ν*t)]

theorem kernel_firstTail (ν t : ℝ) :
    (ν*∫ s in 0..t, Real.exp (-ν*(t-s))*firstTail ν s) = secondTail ν t := by
  unfold firstTail secondTail
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc]
  rw [LikelihoodCalculus.pulse_step_convolution]
  unfold LikelihoodCalculus.newPulse
  simp only [neg_mul]
  ring

theorem kernel_secondTail (ν t : ℝ) :
    (ν*∫ s in 0..t, Real.exp (-ν*(t-s))*secondTail ν s) = thirdTail ν t := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-ν*(t-s))-
    Real.exp (-ν*t)*(ν*s+(ν*s)^2/2)
  have hd (s : ℝ) : HasDerivAt F
      (ν*Real.exp (-ν*(t-s))*secondTail ν s) s := by
    have he : Real.exp (-ν*(t-s))*Real.exp (-ν*s) = Real.exp (-ν*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h₁ := (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-ν)).exp
    have h₂ := (((hasDerivAt_id s).const_mul ν).add
      ((((hasDerivAt_id s).const_mul ν).pow 2).div_const 2)).const_mul
        (Real.exp (-ν*t))
    convert h₁.sub h₂ using 1
    · rfl
    · dsimp [secondTail]
      simp only [mul_one,zero_sub,mul_neg,neg_neg,pow_one]
      linear_combination -ν*(1+ν*s)*he
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc]
  have hi : IntervalIntegrable
      (fun s ↦ ν*Real.exp (-ν*(t-s))*secondTail ν s) volume 0 t :=
    (by unfold secondTail; fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hi]
  simp only [F,thirdTail,sub_self,mul_zero,Real.exp_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,add_zero,sub_zero]
  ring

theorem expConv_zero_mul (ν t c : ℝ) (f : ℝ → ℝ) :
    expConv ν 0 (fun s ↦ c*f s) t = c*expConv ν 0 f t := by
  unfold expConv
  rw [show (fun s ↦ Real.exp (ν*s)*(c*f s)) =
    (fun s ↦ c*(Real.exp (ν*s)*f s)) by funext s; ring,
    intervalIntegral.integral_const_mul]
  ring

theorem convolution_error_envelope {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (f g E : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 t)
    (hg : IntervalIntegrable g volume 0 t) (hE : IntervalIntegrable E volume 0 t)
    (he : ∀ s ∈ Icc 0 t, |f s - g s| ≤ E s) :
    |expConv ν 0 f t-expConv ν 0 g t| ≤ expConv ν 0 E t := by
  have hh := expConv_sub_le hν ht hf hg (show |(0 : ℝ)-0| ≤ 0 by norm_num)
  simp only [zero_add] at hh
  apply hh.trans
  rw [expConv_eq, mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_left _ hν.le
  apply intervalIntegral.integral_mono_on ht
    ((hf.sub hg).abs.continuousOn_mul (by fun_prop))
    (hE.continuousOn_mul (by fun_prop))
  exact fun s hs ↦ mul_le_mul_of_nonneg_left (he s hs) (Real.exp_pos _).le

theorem expConv_firstTail (ν t : ℝ) :
    expConv ν 0 (firstTail ν) t = secondTail ν t := by
  simpa only [expConv_eq,mul_zero,zero_add] using kernel_firstTail ν t

theorem expConv_secondTail (ν t : ℝ) :
    expConv ν 0 (secondTail ν) t = thirdTail ν t := by
  simpa only [expConv_eq,mul_zero,zero_add] using kernel_secondTail ν t

theorem secondTail_nonneg {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    0 ≤ secondTail ν t := by
  rw [← kernel_firstTail ν t]
  exact mul_nonneg hν (intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (firstTail_nonneg hν hs.1))

theorem thirdTail_nonneg {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    0 ≤ thirdTail ν t := by
  rw [← kernel_secondTail ν t]
  exact mul_nonneg hν (intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (secondTail_nonneg hν hs.1))

end
end MindFormal.A617Judgment.Episodes
