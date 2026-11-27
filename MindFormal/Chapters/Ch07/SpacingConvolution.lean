import MindFormal.Chapters.Ch07.RateSpectra
import MindFormal.Chapters.Ch07.SpacingKernel
import MindFormal.Chapters.Ch07.SpacingSpectrum
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Impulse cross-writes and exact remaining binding integrals. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Real
open scoped BigOperators
namespace SpacingConvolution

theorem exponential {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, exp (-a*t))=1/a := by
  simpa using integral_exp_mul_Ioi (a := -a) (by linarith) 0

theorem first_moment {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, t*exp (-a*t))=1/a^2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
  norm_num [Gamma_two,Real.rpow_two,neg_mul] at h
  simpa [one_div_pow] using h

theorem exponential_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ exp (-a*t)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith) 0

theorem moment_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t*exp (-a*t)) (Ioi 0) := by
  apply integrableOn_of_integral_ne_zero
  rw [first_moment ha]
  positivity

/-- Unit activity/trace impulses at times 0 and z. The correcting term
and BOTH binding cross products evaluate to 12.25's same-rate kernel. -/
theorem shared_rate (beta z : ℝ) :
    (1-beta)*z*exp (-z)/3+beta*(∫ t : ℝ in Ioi 0,
      (exp (-(t+z))/3)*(t*exp (-t)/3)+
      ((t+z)*exp (-(t+z))/3)*(exp (-t)/3))=SpacingKernel.kernel beta z := by
  have he (t : ℝ) :
      (exp (-(t+z))/3)*(t*exp (-t)/3)+
      ((t+z)*exp (-(t+z))/3)*(exp (-t)/3)=
      exp (-z)/9*(2*(t*exp (-(2:ℝ)*t))+z*exp (-(2:ℝ)*t)) := by
    rw [show -(t+z)= -z+-t by ring,exp_add,show -(2:ℝ)*t=(-t)+(-t) by ring,exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_add ((moment_integrable (by norm_num : 0 < (2:ℝ))).const_mul 2)
    ((exponential_integrable (by norm_num : 0 < (2:ℝ))).const_mul z),
    integral_const_mul,integral_const_mul,first_moment (by norm_num : 0 < (2:ℝ)),
    exponential (by norm_num : 0 < (2:ℝ))]
  unfold SpacingKernel.kernel
  ring

/-- The exact finite-delay tail retained in 12.25, not discarded. -/
theorem shared_tail (x r : ℝ) :
    (∫ t : ℝ in Ioi 0, (x*exp (-t))*((r+x*t)*exp (-t)))=x*r/2+x^2/4 := by
  have he (t : ℝ) : (x*exp (-t))*((r+x*t)*exp (-t))=
      x*r*exp (-(2:ℝ)*t)+x^2*(t*exp (-(2:ℝ)*t)) := by
    rw [show -(2:ℝ)*t=(-t)+(-t) by ring,exp_add]
    ring
  simp_rw [he]
  rw [integral_add ((exponential_integrable (by norm_num : 0 < (2:ℝ))).const_mul _)
    ((moment_integrable (by norm_num : 0 < (2:ℝ))).const_mul _),
    integral_const_mul,integral_const_mul,exponential (by norm_num : 0 < (2:ℝ)),
    first_moment (by norm_num : 0 < (2:ℝ))]
  ring

/-- The different-rate blank's complete binding tail is SP8. -/
theorem slow_tail {lam : ℝ} (hl : 0 < lam) (h1 : lam < 1) (x r : ℝ) :
    (∫ t : ℝ in Ioi 0, (x*exp (-t))*(r*exp (-lam*t)+
      lam*x*(exp (-lam*t)-exp (-t))/(1-lam)))=
      x*r/(1+lam)+lam*x^2/(2*(1+lam)) := by
  have he (t : ℝ) : (x*exp (-t))*(r*exp (-lam*t)+
      lam*x*(exp (-lam*t)-exp (-t))/(1-lam))=
      (x*r+lam*x^2/(1-lam))*exp (-(1+lam)*t)-
        (lam*x^2/(1-lam))*exp (-(2:ℝ)*t) := by
    rw [show -(1+lam)*t=(-t)+(-lam*t) by ring,exp_add,
      show -(2:ℝ)*t=(-t)+(-t) by ring,exp_add]
    field_simp
    ring
  simp_rw [he]
  rw [integral_sub ((exponential_integrable (by linarith : 0 < 1+lam)).const_mul _)
    ((exponential_integrable (by norm_num : 0 < (2:ℝ))).const_mul _),
    integral_const_mul,integral_const_mul,exponential (by linarith : 0 < 1+lam),
    exponential (by norm_num : 0 < (2:ℝ))]
  have hne : 1-lam ≠ 0 := by linarith
  field_simp
  ring

/-- SP6 evaluates correction and both cross-binding writes for each slow
trace. There is one learned relation, not a separately learned rate bank. -/
theorem slow_rate {lam : ℝ} (hl : 0 < lam) (h1 : lam < 1) (beta z : ℝ) :
    (1-beta)*lam*(exp (-lam*z)-exp (-z))/(3*(1-lam))+
      beta*(∫ t : ℝ in Ioi 0,
        (exp (-(t+z))/3)*(lam*(exp (-lam*t)-exp (-t))/(3*(1-lam)))+
        (lam*(exp (-lam*(t+z))-exp (-(t+z)))/(3*(1-lam)))*(exp (-t)/3))=
      SpacingSpectrum.kernel beta lam z := by
  have he (t : ℝ) :
      (exp (-(t+z))/3)*(lam*(exp (-lam*t)-exp (-t))/(3*(1-lam)))+
        (lam*(exp (-lam*(t+z))-exp (-(t+z)))/(3*(1-lam)))*(exp (-t)/3)=
      lam/(9*(1-lam))*(exp (-z)+exp (-lam*z))*exp (-(1+lam)*t)-
        (2*lam*exp (-z)/(9*(1-lam)))*exp (-(2:ℝ)*t) := by
    rw [show -(t+z)= -z+-t by ring,exp_add,
      show -lam*(t+z)= -lam*z+-lam*t by ring,exp_add,
      show -(1+lam)*t=(-t)+(-lam*t) by ring,exp_add,
      show -(2:ℝ)*t=(-t)+(-t) by ring,exp_add]
    field_simp
    ring
  simp_rw [he]
  rw [integral_sub ((exponential_integrable (by linarith : 0 < 1+lam)).const_mul _)
    ((exponential_integrable (by norm_num : 0 < (2:ℝ))).const_mul _),
    integral_const_mul,integral_const_mul,exponential (by linarith : 0 < 1+lam),
    exponential (by norm_num : 0 < (2:ℝ))]
  unfold SpacingSpectrum.kernel SpacingSpectrum.U SpacingSpectrum.V
  have hn : 1-lam ≠ 0 := by linarith
  have hp : 1+lam ≠ 0 := by linarith
  field_simp
  ring

end SpacingConvolution
end
end MindFormal
