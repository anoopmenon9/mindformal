import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Bounded boundary intervals do not change a long-time integral average. -/
namespace MindFormal.A617Settling.FlowAverage
noncomputable section
open Set MeasureTheory Filter Topology

def integralAverage (g : ℝ → ℝ) (T : ℝ) : ℝ := T⁻¹ * ∫ t in 0..T, g t

theorem bounded_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ t, |g t| ≤ C) (a b : ℝ) : IntervalIntegrable g volume a b := by
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
  exact intervalIntegrable_iff.mpr (Integrable.of_bound hg.aestronglyMeasurable C
    (.of_forall fun t ↦ by simpa only [Real.norm_eq_abs] using hb t))

theorem average_floor_bound {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, |g t| ≤ C) {T : ℝ} (hT : 1 ≤ T) :
    ‖integralAverage g T - ((⌊T⌋₊ : ℝ)/T)*integralAverage g ⌊T⌋₊‖ ≤ C/T := by
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hn : 0 < (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hT
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (bounded_intervalIntegrable hg hb 0 ⌊T⌋₊) (bounded_intervalIntegrable hg hb ⌊T⌋₊ T)
  have he : integralAverage g T - ((⌊T⌋₊ : ℝ)/T)*integralAverage g ⌊T⌋₊ =
      T⁻¹ * ∫ t in (⌊T⌋₊ : ℝ)..T, g t := by
    unfold integralAverage
    rw [← hadd]
    field_simp
    ring
  rw [he, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  have hfloor := Nat.floor_le ht.le
  have hgap : |T-(⌊T⌋₊ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hfloor)]
    linarith only [Nat.lt_floor_add_one T]
  calc
    _ ≤ T⁻¹ * (C * |T-(⌊T⌋₊ : ℝ)|) := mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ ↦ by
        simpa only [Real.norm_eq_abs] using hb t)) (inv_nonneg.mpr ht.le)
    _ ≤ T⁻¹ * C := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hC hgap) (inv_nonneg.mpr ht.le)
    _ = _ := by ring

theorem integralAverage_limit {g : ℝ → ℝ} (hg : Measurable g)
    {C c : ℝ} (hC : 0 ≤ C) (hb : ∀ t, |g t| ≤ C)
    (hl : Tendsto (fun n : ℕ ↦ integralAverage g n) atTop (𝓝 c)) :
    Tendsto (integralAverage g) atTop (𝓝 c) := by
  have hd : Tendsto (fun T : ℝ ↦ integralAverage g T -
      ((⌊T⌋₊ : ℝ)/T)*integralAverage g ⌊T⌋₊) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦
      average_floor_bound hg hC hb ht) (tendsto_id.const_div_atTop C)
  have hm := tendsto_nat_floor_div_atTop.mul (hl.comp tendsto_nat_floor_atTop)
  simpa only [Function.comp_apply, zero_add, one_mul, sub_add_cancel] using hd.add hm

theorem average_shift_bound {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ t, |g t| ≤ C) {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) :
    ‖integralAverage (fun t ↦ g (t+c)) T - integralAverage g T‖ ≤ (2*C*c)/T := by
  have he := intervalIntegral.integral_interval_sub_interval_comm
    (bounded_intervalIntegrable hg hb 0 T) (bounded_intervalIntegrable hg hb c (c+T))
    (bounded_intervalIntegrable hg hb 0 c)
  have hsum : (∫ t in c..c+T, g t) - ∫ t in 0..T, g t =
      (∫ t in T..T+c, g t) - ∫ t in 0..c, g t := by
    rw [add_comm c T] at he
    rw [add_comm c T]
    linarith only [he]
  unfold integralAverage
  rw [← mul_sub, intervalIntegral.integral_comp_add_right]
  simp only [zero_add]
  rw [add_comm T c, hsum, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hT]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T+c)
    (fun t _ ↦ show ‖g t‖ ≤ C from by simpa only [Real.norm_eq_abs] using hb t)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := c)
    (fun t _ ↦ show ‖g t‖ ≤ C from by simpa only [Real.norm_eq_abs] using hb t)
  simp only [add_sub_cancel_left, sub_zero, abs_of_nonneg hc] at h1 h2
  calc
    _ ≤ T⁻¹ * (C*c+C*c) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h1 h2)) (inv_nonneg.mpr hT.le)
    _ = _ := by ring

theorem integralAverage_shift_limit {g : ℝ → ℝ} (hg : Measurable g)
    {C l c : ℝ} (hb : ∀ t, |g t| ≤ C) (hc : 0 ≤ c)
    (hl : Tendsto (integralAverage g) atTop (𝓝 l)) :
    Tendsto (integralAverage (fun t ↦ g (t+c))) atTop (𝓝 l) := by
  have hd : Tendsto (fun T ↦ integralAverage (fun t ↦ g (t+c)) T - integralAverage g T)
      atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
      average_shift_bound hg hb ht hc) (tendsto_id.const_div_atTop (2*C*c))
  simpa only [zero_add, sub_add_cancel] using hd.add hl

end
end MindFormal.A617Settling.FlowAverage
