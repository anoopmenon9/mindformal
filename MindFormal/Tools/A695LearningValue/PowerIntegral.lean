import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Asymptotics.Defs

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
open Set MeasureTheory Filter Asymptotics
open scoped Topology

/-- Integrating an actual power remainder raises its degree by one. -/
theorem integral_power_error (f g : ℝ → ℝ) (n : ℕ) (C : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hb : ∀ s ∈ Icc 0 t, |f s - g s| ≤ C * s ^ n) :
    |(∫ s in (0 : ℝ)..t,f s)-(∫ s in (0 : ℝ)..t,g s)| ≤ C*t^(n+1)/(n+1) := by
  rw [← intervalIntegral.integral_sub hf hg]
  have hh := (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun s ↦ f s-g s) ht).trans
    (intervalIntegral.integral_mono_on ht (hf.sub hg).abs
      ((show Continuous (fun s : ℝ ↦ C*s ^ n) by fun_prop).intervalIntegrable 0 t) hb)
  rw [intervalIntegral.integral_const_mul,integral_pow] at hh
  simpa only [zero_pow (Nat.succ_ne_zero n),sub_zero,mul_div_assoc] using hh

/-- A one-sided explicit remainder is the usual one-sided big-O statement. -/
theorem isBigO_power_of_bound (f : ℝ → ℝ) (n : ℕ) (C h : ℝ) (hh : 0 < h)
    (hb : ∀ t ∈ Icc 0 h, |f t| ≤ C * t ^ n) :
    f =O[𝓝[≥] (0 : ℝ)] (fun t ↦ t ^ n) := by
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [Ico_mem_nhdsGE hh] with t ht
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1 n)] using
    hb t ⟨ht.1,ht.2.le⟩

end MindFormal.A695LearningValue
