import MindFormal.Tools.ReflectedOU.IntegratingFactor
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

theorem decay_integral_upper {ν t x0 b : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (hx0 : 0 ≤ x0)
    (f : ℝ → ℝ) (hc : Continuous f)
    (hb : ∀ u ∈ Icc (0 : ℝ) t, f u ≤ x0 * Real.exp (-ν * u) + b) :
    (∫ u in (0 : ℝ)..t,f u) ≤ x0/ν+b*t := by
  have hec : Continuous (fun u : ℝ ↦ Real.exp (-ν*u)) := by fun_prop
  have he := ReflectedOU.decay_integral ν 0 t
  rw [intervalIntegral.integral_const_mul] at he
  simp only [mul_zero,Real.exp_zero] at he
  have hE : (∫ u in (0 : ℝ)..t,Real.exp (-ν*u)) ≤ 1/ν := by
    apply (le_div_iff₀ hν).mpr
    nlinarith [Real.exp_pos (-ν*t)]
  have hm := intervalIntegral.integral_mono_on (μ := volume) ht (hc.intervalIntegrable _ _)
    ((hec.const_mul x0 |>.add continuous_const).intervalIntegrable _ _) hb
  change (∫ u in (0 : ℝ)..t,f u) ≤ (∫ u in (0 : ℝ)..t,x0*Real.exp (-ν*u)+b) at hm
  rw [intervalIntegral.integral_add ((hec.const_mul x0).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hm
  have hh := mul_le_mul_of_nonneg_left hE hx0
  simp only [mul_one_div] at hh
  linarith

end
end MindFormal.RetellingSeparation
