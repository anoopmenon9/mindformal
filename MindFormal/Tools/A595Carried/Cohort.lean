import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Uniform threshold mass, including both clipped endpoints. -/
theorem uniform_cohort {lo hi c : ℝ} (h : lo < hi) :
    volume.real (Icc lo hi ∩ Iic c) / (hi - lo) = max 0 (min 1 ((c - lo) / (hi - lo))) := by
  have hpos : 0 < hi - lo := by linarith
  have hset : Icc lo hi ∩ Iic c = Icc lo (min hi c) := by
    ext y; simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]; tauto
  rw [hset, Real.volume_real_Icc]
  rcases le_total c lo with h1 | h1
  · have : min hi c - lo ≤ 0 := by have := min_le_right hi c; linarith
    rw [max_eq_right this, zero_div]
    have : (c - lo) / (hi - lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    rw [max_eq_left (le_trans (min_le_right _ _) this)]
  rcases le_total c hi with h2 | h2
  · rw [min_eq_right h2, max_eq_left (by linarith)]
    have h3 : (c - lo) / (hi - lo) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    rw [min_eq_right h3, max_eq_right (div_nonneg (by linarith) hpos.le)]
  · rw [min_eq_left h2, max_eq_left (by linarith), div_self hpos.ne']
    have h3 : 1 ≤ (c - lo) / (hi - lo) := (one_le_div hpos).mpr (by linarith)
    rw [min_eq_left h3, max_eq_right zero_le_one]

/-- The clamp [a]_{[0,1]} moves by at most a shift δ ≥ 0 of its argument. -/
theorem clamp_shift (a δ : ℝ) (hδ : 0 ≤ δ) :
    max 0 (min 1 (a + δ)) ≤ max 0 (min 1 a) + δ ∧ max 0 (min 1 a) - δ ≤ max 0 (min 1 (a - δ)) := by
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- 12.30 (RC10.6): thresholds uniform on [ω_lo,ω_hi] average the indicator of ω ≤ y to
[(y−ω_lo)/(ω_hi−ω_lo)]_{[0,1]}. -/
theorem uniform_indicator_average {lo hi y : ℝ} (h : lo < hi) :
    IntervalIntegrable (fun ω ↦ if ω ≤ y then (1:ℝ) else 0) volume lo hi ∧
    (∫ ω in lo..hi, if ω ≤ y then (1:ℝ) else 0) =
      (hi - lo) * max 0 (min 1 ((y - lo) / (hi - lo))) := by
  have hpos : 0 < hi - lo := by linarith
  have hfun : (fun ω ↦ if ω ≤ y then (1:ℝ) else 0) = (Iic y).indicator (fun _ ↦ 1) := by
    funext ω; simp [Set.indicator, mem_Iic]
  rw [hfun]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr
    ((((continuous_const (y := (1:ℝ))).integrableOn_Icc (a := lo) (b := hi)).mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Iic), ?_⟩
  rw [intervalIntegral.integral_of_le h.le, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  have hset : Iic y ∩ Ioc lo hi = Ioc lo (min hi y) := by
    ext ω; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  have hc := uniform_cohort (c := y) h
  have hset2 : Icc lo hi ∩ Iic y = Icc lo (min hi y) := by
    ext ω; simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]; tauto
  rw [hset2, Real.volume_real_Icc] at hc
  rw [hset, Real.volume_real_Ioc, ← hc]
  field_simp

/-- 12.30 (RC10.22): if, for every threshold ω of a uniform cohort on [ω_lo,ω_hi], the act
probability p(ω) is at least the reference indicator of ω ≤ Ō−ε_O less ε and at most that of ω ≤
Ō+ε_O plus ε, the cohort average is within ε_O/(ω_hi−ω_lo)+ε of the reference cohort probability
[(Ō−ω_lo)/(ω_hi−ω_lo)]_{[0,1]}. -/
theorem cohort_band {lo hi c e ε : ℝ} (h : lo < hi) (he : 0 ≤ e) (p : ℝ → ℝ)
    (hp : IntervalIntegrable p volume lo hi)
    (hlow : ∀ ω ∈ Icc lo hi, (if ω ≤ c - e then (1:ℝ) else 0) - ε ≤ p ω)
    (hup : ∀ ω ∈ Icc lo hi, p ω ≤ (if ω ≤ c + e then (1:ℝ) else 0) + ε) :
    |(∫ ω in lo..hi, p ω) / (hi - lo) - max 0 (min 1 ((c - lo) / (hi - lo)))| ≤
      e / (hi - lo) + ε := by
  have hpos : 0 < hi - lo := by linarith
  obtain ⟨i1, e1⟩ := uniform_indicator_average (y := c - e) h
  obtain ⟨i2, e2⟩ := uniform_indicator_average (y := c + e) h
  have hlo := intervalIntegral.integral_mono_on h.le (i1.sub intervalIntegrable_const) hp hlow
  have hhi := intervalIntegral.integral_mono_on h.le hp (i2.add intervalIntegrable_const) hup
  rw [intervalIntegral.integral_sub i1 intervalIntegrable_const, e1,
    intervalIntegral.integral_const, smul_eq_mul] at hlo
  rw [intervalIntegral.integral_add i2 intervalIntegrable_const, e2,
    intervalIntegral.integral_const, smul_eq_mul] at hhi
  have hδ : 0 ≤ e / (hi - lo) := div_nonneg he hpos.le
  have s1 : (c + e - lo) / (hi - lo) = (c - lo) / (hi - lo) + e / (hi - lo) := by ring
  have s2 : (c - e - lo) / (hi - lo) = (c - lo) / (hi - lo) - e / (hi - lo) := by ring
  obtain ⟨c1, c2⟩ := clamp_shift ((c - lo) / (hi - lo)) _ hδ
  rw [s1] at hhi; rw [s2] at hlo
  have m1 := mul_le_mul_of_nonneg_left c1 hpos.le
  have m2 := mul_le_mul_of_nonneg_left c2 hpos.le
  have q1 : max 0 (min 1 ((c - lo) / (hi - lo))) - e / (hi - lo) - ε ≤
      (∫ ω in lo..hi, p ω) / (hi - lo) := by
    rw [le_div_iff₀ hpos]; nlinarith
  have q2 : (∫ ω in lo..hi, p ω) / (hi - lo) ≤
      max 0 (min 1 ((c - lo) / (hi - lo))) + e / (hi - lo) + ε := by
    rw [div_le_iff₀ hpos]; nlinarith
  rw [abs_le]; constructor <;> linarith

end
end MindFormal.A595Carried
