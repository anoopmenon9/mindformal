import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NeutralKernels
noncomputable section
open Set MeasureTheory

def shape (t : ℝ) : ℝ := 1-(1+t)*Real.exp (-t)

theorem shape_deriv (t : ℝ) : HasDerivAt shape (t*Real.exp (-t)) t := by
  convert (hasDerivAt_const t (1:ℝ)).sub
    (((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).mul
      ((hasDerivAt_id t).neg.exp)) using 1
  all_goals first | ext s | skip
  all_goals simp only [shape,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,id_eq]
  all_goals ring

theorem shape_integral (t : ℝ) :
    (∫ s in (0:ℝ)..t,s*Real.exp (-s)) = shape t := by
  have hc : Continuous (fun s : ℝ ↦ s*Real.exp (-s)) := by fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ shape_deriv s) (hc.intervalIntegrable 0 t)
  simpa [shape] using hh

theorem shape_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ shape t := by
  rw [← shape_integral]
  exact intervalIntegral.integral_nonneg ht (fun s hs ↦ mul_nonneg hs.1 (Real.exp_pos _).le)

theorem shape_lower {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 10) :
    (9/20)*t^2 ≤ shape t := by
  have hf : Continuous (fun s : ℝ ↦ (9/10)*s) := by fun_prop
  have hg : Continuous (fun s : ℝ ↦ s*Real.exp (-s)) := by fun_prop
  have hh := intervalIntegral.integral_mono_on (μ := volume) ht
    (hf.intervalIntegrable 0 t) (hg.intervalIntegrable 0 t) (by
      intro s hs
      have he := Real.add_one_le_exp (-s)
      have he' : (9/10:ℝ) ≤ Real.exp (-s) := by linarith [hs.2]
      simpa only [mul_comm (9/10 : ℝ)] using mul_le_mul_of_nonneg_left he' hs.1)
  rw [intervalIntegral.integral_const_mul,integral_id,shape_integral] at hh
  norm_num only [zero_pow,sub_zero] at hh
  nlinarith

end
end MindFormal.A695LearningValue.NeutralKernels
