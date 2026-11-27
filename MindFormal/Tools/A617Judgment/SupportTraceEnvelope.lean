import MindFormal.Tools.A617Judgment.SupportDecayIntegrals
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory

def blankXEnvelope (X γ e t : ℝ) : ℝ := X*Real.exp (-γ*t)+e
def blankREnvelope (X lr c e t : ℝ) : ℝ := X*(1+lr*t)*Real.exp (-c*t)+e

/-- The exact restarted D4 convolution has the common min-rate S18
envelope, retaining the entering trace and blank innovation floor. -/
theorem trace_envelope {lr γ c X e r0 t : ℝ} (hlr : 0 < lr) (ht : 0 ≤ t)
    (hclr : c ≤ lr) (hcγ : c ≤ γ) (hX : 0 ≤ X) (he : 0 ≤ e) (hr0 : r0 ≤ X)
    (x : ℝ → ℝ) (hx : Continuous x)
    (hxb : ∀ s ∈ Icc 0 t, x s ≤ blankXEnvelope X γ e s) :
    expConv lr r0 x t ≤ blankREnvelope X lr c e t := by
  have hk (s : ℝ) (hs : s ∈ Icc 0 t) :
      Real.exp (-lr*(t-s))*Real.exp (-γ*s) ≤ Real.exp (-c*t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hclr (sub_nonneg.mpr hs.2)
    have h2 := mul_le_mul_of_nonneg_right hcγ hs.1
    linarith
  have hi : (∫ s in 0..t,Real.exp (-lr*(t-s))*x s) ≤
      ∫ s in 0..t,X*Real.exp (-c*t)+e*Real.exp (-lr*(t-s)) := by
    apply intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous (fun s ↦ Real.exp (-lr*(t-s))*x s)).intervalIntegrable 0 t)
      ((by fun_prop : Continuous (fun s ↦ X*Real.exp (-c*t)+e*Real.exp
          (-lr*(t-s)))).intervalIntegrable 0 t)
    intro s hs
    have h1 := mul_le_mul_of_nonneg_left (hxb s hs) (Real.exp_pos (-lr*(t-s))).le
    have h2 := mul_le_mul_of_nonneg_left (hk s hs) hX
    dsimp only [blankXEnvelope] at h1
    nlinarith
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous (fun s ↦ e*Real.exp (-lr*(t-s)))).intervalIntegrable 0 t),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at hi
  simp only [sub_zero,smul_eq_mul] at hi
  have hfirst : Real.exp (-lr*t)*r0 ≤ X*Real.exp (-c*t) := by
    apply (mul_le_mul_of_nonneg_left hr0 (Real.exp_pos _).le).trans
    have hh : Real.exp (-lr*t) ≤ Real.exp (-c*t) := Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hclr ht])
    nlinarith [mul_le_mul_of_nonneg_right hh hX]
  have hkernel := expKernel_integral hlr t
  have hkernelE := congrArg (fun z : ℝ ↦ e*z) hkernel
  have hscaled := mul_le_mul_of_nonneg_left hi hlr.le
  rw [expConv_eq]
  unfold blankREnvelope
  have hepos : 0 ≤ e*Real.exp (-lr*t) := mul_nonneg he (Real.exp_pos _).le
  nlinarith

end
end MindFormal.A617Judgment.SupportLearning
