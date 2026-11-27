import MindFormal.Tools.A695LearningValue.PowerIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

/-- The first-order integrand limit gives the quadratic integral limit.
This is a deterministic statement; it does not center any innovation. -/
theorem quadratic_integral_tendsto (f : ℝ → ℝ) (hf : Continuous f) (hzero : f 0 = 0)
    {C : ℝ} (hlim : Tendsto (fun t ↦ f t / t) (𝓝[>] (0 : ℝ)) (𝓝 C)) :
    Tendsto (fun t ↦ (∫ s in (0:ℝ)..t,f s)/t^2) (𝓝[>] (0 : ℝ)) (𝓝 (C/2)) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht htd
  have ht0 : 0 < t := ht
  have hpow : 0 < t^2 := sq_pos_of_pos ht0
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : |f s-C*s| ≤ ε*s := by
    rcases eq_or_lt_of_le hs.1 with hz | hz
    · rw [← hz,hzero];norm_num
    · have hd0 : dist s (0:ℝ) < δ := by
        rw [Real.dist_eq,sub_zero,abs_of_pos hz]
        rw [Real.dist_eq,sub_zero,abs_of_pos ht0] at htd
        exact hs.2.trans_lt htd
      have he := (hd hz hd0).le
      rw [Real.dist_eq] at he
      have hid : f s-C*s=(f s/s-C)*s := by field_simp
      rw [hid,abs_mul,abs_of_pos hz]
      exact mul_le_mul_of_nonneg_right he hz.le
  have he := integral_power_error f (fun s ↦ C*s) 1 ε ht0.le
    (hf.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    (by simpa only [pow_one] using hb)
  have hI : (∫ s in (0:ℝ)..t,C*s)=C*t^2/2 := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [hI] at he
  have hnorm : dist ((∫ s in (0:ℝ)..t,f s)/t^2) (C/2)=
      |(∫ s in (0:ℝ)..t,f s)-C*t^2/2|/t^2 := by
    rw [Real.dist_eq]
    calc
      _ = |((∫ s in (0:ℝ)..t,f s)-C*t^2/2)/t^2| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_div,abs_of_pos hpow]
  rw [hnorm]
  have hle : |(∫ s in (0:ℝ)..t,f s)-C*t^2/2|/t^2 ≤ ε/2 := by
    apply (div_le_iff₀ hpow).mpr
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at he
    nlinarith
  exact hle.trans_lt (by linarith)

/-- An explicit integrand envelope bounds the normalized integral. -/
theorem quadratic_integral_bound (f : ℝ → ℝ) {t Z : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hb : ∀ s ∈ Icc 0 t, |f s| ≤ Z * s) :
    |∫ s in (0:ℝ)..t,f s| ≤ Z*t^2/2 := by
  simpa only [intervalIntegral.integral_zero,sub_zero,Nat.reduceAdd,Nat.cast_one,
    one_add_one_eq_two] using integral_power_error f (fun _ ↦ 0) 1 Z ht hf
    intervalIntegrable_const (by simpa only [sub_zero,pow_one] using hb)

end
end MindFormal.A695LearningValue
