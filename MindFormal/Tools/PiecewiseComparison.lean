import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

/-! Explicit finite comparison paths and their complete convolution error. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- The weight of a comparison cell at time `t`, including a cell cut at `t`. -/
def comparisonWeight (ν t a b : ℝ) : ℝ :=
  Real.exp (-ν * (t - min t b)) - Real.exp (-ν * (t - min t a))

/-- An explicitly computed finite comparison, from its start and cell targets. -/
def piecewiseComparison (ν x0 : ℝ) (a : ℕ → ℝ) (v : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-ν * t) * x0 + ∑ k ∈ Finset.range K, comparisonWeight ν t (a k) (a (k+1)) * v k

/-- A comparison cell has nonnegative weight for nonnegative rate and ordered ends. -/
theorem comparisonWeight_nonneg {ν t a b : ℝ} (hν : 0 ≤ ν) (hab : a ≤ b) :
    0 ≤ comparisonWeight ν t a b := by
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  have := min_le_min_left t hab
  nlinarith

/-- Exact mass of the exponential kernel on an arbitrary cell. -/
theorem expKernel_cell {ν : ℝ} (hν : 0 < ν) (t a b : ℝ) :
    ν * (∫ s in a..b, Real.exp (-ν * (t-s))) =
      Real.exp (-ν * (t-b)) - Real.exp (-ν * (t-a)) := by
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun s ↦ Real.exp (-ν * (t-s)) / ν)
      (Real.exp (-ν * (t-s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s ↦ -ν * (t-s)) ν s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (-ν)
    convert h1.exp.div_const ν using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s ↦ Real.exp (-ν * (t-s))).intervalIntegrable _ _)]
  field_simp

/-- A cell's comparison error pays its exact exponential weight. -/
theorem expKernel_cell_error {ν t a b v d : ℝ} (hν : 0 < ν) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (he : ∀ s ∈ Ioo a b, |f s - v| ≤ d) :
    |ν * (∫ s in a..b, Real.exp (-ν * (t-s)) * f s) -
      (Real.exp (-ν * (t-b)) - Real.exp (-ν * (t-a))) * v| ≤
      (Real.exp (-ν * (t-b)) - Real.exp (-ν * (t-a))) * d := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-ν * (t-s))) := by fun_prop
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-ν * (t-s)) * (f s-v)) volume a b :=
    (hf.sub intervalIntegrable_const).continuousOn_mul hc.continuousOn
  have hid : ν * (∫ s in a..b, Real.exp (-ν * (t-s)) * f s) -
      (Real.exp (-ν * (t-b)) - Real.exp (-ν * (t-a))) * v =
      ν * (∫ s in a..b, Real.exp (-ν * (t-s)) * (f s-v)) := by
    rw [show (fun s ↦ Real.exp (-ν * (t-s)) * (f s-v)) =
      (fun s ↦ Real.exp (-ν * (t-s)) * f s - Real.exp (-ν * (t-s)) * v) from
        funext fun s ↦ mul_sub _ _ _]
    rw [intervalIntegral.integral_sub (hf.continuousOn_mul hc.continuousOn)
      ((hc.mul_const v).intervalIntegrable a b), intervalIntegral.integral_mul_const]
    rw [← expKernel_cell hν t a b]
    ring
  rw [hid, abs_mul, abs_of_pos hν]
  calc
    _ ≤ ν * (∫ s in a..b, |Real.exp (-ν * (t-s)) * (f s-v)|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hab) hν.le
    _ ≤ ν * (∫ s in a..b, Real.exp (-ν * (t-s)) * d) := by
      apply mul_le_mul_of_nonneg_left _ hν.le
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab hint.abs
        ((hc.mul_const d).intervalIntegrable a b)
      intro s hs
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (he s hs) (Real.exp_pos _).le
    _ = _ := by rw [intervalIntegral.integral_mul_const, ← mul_assoc, expKernel_cell hν]

/-- J13 at every time: a finite partition, coefficient-wise cell allowances and
an entering-state allowance give an explicit comparison and an explicit error.
The convolution's target can move arbitrarily within these allowances. -/
theorem piecewiseComparison_error {ν x0 xb0 d0 H t : ℝ} (hν : 0 < ν)
    (ht : t ∈ Icc 0 H) (a : ℕ → ℝ) (K : ℕ) (ha : Monotone a)
    (ha0 : a 0 = 0) (haK : a K = H) (v d : ℕ → ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 H) (hstart : |x0 - xb0| ≤ d0)
    (he : ∀ k < K, ∀ s ∈ Ioo (a k) (a (k + 1)), |f s - v k| ≤ d k) :
    |expConv ν x0 f t - piecewiseComparison ν xb0 a v K t| ≤
      Real.exp (-ν*t)*d0 + ∑ k ∈ Finset.range K,
        comparisonWeight ν t (a k) (a (k+1)) * d k := by
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ ha0 ▸ ha (Nat.zero_le k)
  have hfcell : ∀ k < K, IntervalIntegrable f volume (min t (a k)) (min t (a (k+1))) := by
    intro k hk
    apply hf.mono_set
    rw [uIcc_of_le (min_le_min_left _ (ha (Nat.le_succ k))), uIcc_of_le (ht.1.trans ht.2)]
    intro s hs
    exact ⟨(le_min ht.1 (ha_nonneg k)).trans hs.1, hs.2.trans ((min_le_left _ _).trans ht.2)⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k ↦ min t (a k))
    (n := K) (f := fun s ↦ Real.exp (-ν*(t-s))*f s)
    (fun k hk ↦ (hfcell k hk).continuousOn_mul (by fun_prop))
  rw [ha0, haK, min_eq_right ht.1, min_eq_left ht.2] at hsum
  have hcell : ∀ k ∈ Finset.range K,
      |ν * (∫ s in min t (a k)..min t (a (k+1)), Real.exp (-ν*(t-s))*f s) -
        comparisonWeight ν t (a k) (a (k+1)) * v k| ≤
        comparisonWeight ν t (a k) (a (k+1)) * d k := by
    intro k hk
    by_cases hkt : a k ≤ t
    · apply expKernel_cell_error hν (min_le_min_left _ (ha (Nat.le_succ k)))
        (hfcell k (Finset.mem_range.mp hk))
      intro s hs
      exact he k (Finset.mem_range.mp hk) s
        ⟨by simpa [min_eq_right hkt] using hs.1, hs.2.trans_le (min_le_right _ _)⟩
    · have hta : t ≤ a k := (le_of_not_ge hkt)
      have htb : t ≤ a (k+1) := hta.trans (ha (Nat.le_succ k))
      simp [comparisonWeight, min_eq_left hta, min_eq_left htb]
  rw [expConv_eq, ← hsum, Finset.mul_sum]
  unfold piecewiseComparison
  have hid : Real.exp (-ν*t)*x0 +
      ∑ k ∈ Finset.range K, ν * (∫ s in min t (a k)..min t (a (k+1)), Real.exp (-ν*(t-s))*f s) -
      (Real.exp (-ν*t)*xb0 + ∑ k ∈ Finset.range K, comparisonWeight ν t (a k) (a (k+1))*v k) =
      Real.exp (-ν*t)*(x0-xb0) + ∑ k ∈ Finset.range K,
        (ν * (∫ s in min t (a k)..min t (a (k+1)), Real.exp (-ν*(t-s))*f s) -
          comparisonWeight ν t (a k) (a (k+1))*v k) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hid]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hstart (Real.exp_pos _).le
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)

end
end MindFormal
