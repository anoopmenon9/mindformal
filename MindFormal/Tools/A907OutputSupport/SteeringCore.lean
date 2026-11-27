import MindFormal.Tools.A907OutputSupport.Profile
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The deterministic score inequalities of the steering profile. Activity is
nonnegative and bounded, value projections stay within a small error of the
profile, and the scores are `c x + projection`. Each output is below its
threshold outside its own tents and above it at their peaks. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set
open scoped BigOperators NNReal
open MeasureTheory
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {C : Type*} {m : ℕ}

/-- The steering profile of output `i`: a start ramp from its initial projection
down to its base, then one tent to `high` for each turn of `i` in the word. -/
def profile (word : Fin m → C) (s : Fin m → ℝ) (ρ tr low high : ℝ) (P : C → ℝ) (i : C)
    (t : ℝ) : ℝ :=
  (min (P i) low - P i) * clamp01 (t / tr) +
    ∑ k, if word k = i then (high - min (P i) low) * tent (s k) ρ t else 0

theorem profile_sum_zero {word : Fin m → C} {s : Fin m → ℝ} {ρ high base t : ℝ} {i : C}
    (hρ : 0 < ρ) (hout : ∀ k, word k = i → t ≤ s k ∨ s k + 2 * ρ ≤ t) :
    (∑ k, if word k = i then (high - base) * tent (s k) ρ t else 0) = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hk
  · rcases hout k hk with h | h
    · rw [tent_eq_zero_of_le hρ h, mul_zero]
    · rw [tent_eq_zero_of_ge hρ h, mul_zero]
  · rfl

/-- **Quiet scores.** Away from its own tents an output's score is below the
threshold, during the start ramp by the start margin and afterwards by two. -/
theorem steering_quiet (word : Fin m → C) (s : Fin m → ℝ) {ρ tr low high c thr δ eps xC : ℝ}
    (P : C → ℝ) (x proj : C → ℝ → ℝ) (i : C) (t : ℝ)
    (hρ : 0 < ρ) (htr : 0 < tr) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hlow : low = thr - c * xC - 2) (heps1 : eps ≤ δ / 4) (heps2 : eps ≤ 1 / 4)
    (hstart : c * x i 0 + P i - thr ≤ -δ)
    (hxC : x i t ≤ xC) (hxr : t ≤ tr → c * x i t ≤ c * x i 0 + δ / 4)
    (hproj : |proj i t - (P i + profile word s ρ tr low high P i t)| ≤ eps)
    (hs : ∀ k, tr ≤ s k)
    (hout : ∀ k, word k = i → t ≤ s k ∨ s k + 2 * ρ ≤ t) :
    c * x i t + proj i t - thr < 0 := by
  have hp := abs_le.mp hproj
  rcases le_total t tr with h | h
  · have hz : (∑ k, if word k = i then (high - min (P i) low) * tent (s k) ρ t else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs
      · rw [tent_eq_zero_of_le hρ (h.trans (hs k)), mul_zero]
      · rfl
    have hr : 0 ≤ clamp01 (t / tr) := clamp01_nonneg _
    have hm : min (P i) low - P i ≤ 0 := by linarith [min_le_left (P i) low]
    have hprof : profile word s ρ tr low high P i t ≤ 0 := by
      rw [profile, hz, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hm hr
    have := hxr h
    linarith
  · have hone : clamp01 (t / tr) = 1 := clamp01_of_one_le ((one_le_div htr).mpr h)
    have hprof : profile word s ρ tr low high P i t = min (P i) low - P i := by
      rw [profile, hone, mul_one, profile_sum_zero hρ hout, add_zero]
    have hxc : c * x i t ≤ c * xC := mul_le_mul_of_nonneg_left hxC hc
    rw [hprof] at hp
    have hml := min_le_right (P i) low
    linarith

/-- **Peak scores.** At the peak of the tent of its `k`-th turn the output is
above its threshold. Distinct turns are separated by more than the tent. -/
theorem steering_peak (word : Fin m → C) (s : Fin m → ℝ) {ρ tr low high c thr eps : ℝ}
    (P : C → ℝ) (x proj : C → ℝ → ℝ) (k : Fin m)
    (hρ : 0 < ρ) (htr : 0 < tr) (hc : 0 ≤ c) (hhigh : high = thr + 2) (heps2 : eps ≤ 1 / 4)
    (hx0 : 0 ≤ x (word k) (s k + ρ))
    (hproj : |proj (word k) (s k + ρ) -
      (P (word k) + profile word s ρ tr low high P (word k) (s k + ρ))| ≤ eps)
    (hs : tr ≤ s k)
    (hsep : ∀ k', k' ≠ k → word k' = word k →
      s k + ρ ≤ s k' ∨ s k' + 2 * ρ ≤ s k + ρ) :
    0 < c * x (word k) (s k + ρ) + proj (word k) (s k + ρ) - thr := by
  have hp := abs_le.mp hproj
  have hone : clamp01 ((s k + ρ) / tr) = 1 :=
    clamp01_of_one_le ((one_le_div htr).mpr (by linarith))
  have hsum : (∑ k', if word k' = word k then
      (high - min (P (word k)) low) * tent (s k') ρ (s k + ρ) else 0) =
      high - min (P (word k)) low := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, tent_peak hρ, mul_one]
    · intro k' _ hk'
      split_ifs with hw
      · rcases hsep k' hk' hw with h | h
        · rw [tent_eq_zero_of_le hρ h, mul_zero]
        · rw [tent_eq_zero_of_ge hρ h, mul_zero]
      · rfl
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hprof : profile word s ρ tr low high P (word k) (s k + ρ) = high - P (word k) := by
    rw [profile, hone, mul_one, hsum]
    ring
  rw [hprof] at hp
  have := mul_nonneg hc hx0
  linarith

/-- The piecewise-constant rate whose integral is the profile. -/
def profileRate (word : Fin m → C) (s : Fin m → ℝ) (ρ tr low high : ℝ) (P : C → ℝ) (i : C)
    (t : ℝ≥0) : ℝ :=
  (min (P i) low - P i) / tr * (Ioc 0 tr.toNNReal).indicator (fun _ ↦ (1 : ℝ)) t +
    ∑ k, if word k = i then (high - min (P i) low) / ρ *
      ((Ioc (s k).toNNReal (s k + ρ).toNNReal).indicator (fun _ ↦ (1 : ℝ)) t -
        (Ioc (s k + ρ).toNNReal (s k + 2 * ρ).toNNReal).indicator (fun _ ↦ (1 : ℝ)) t)
      else 0

theorem profileRate_measurable (word : Fin m → C) (s : Fin m → ℝ) (ρ tr low high : ℝ)
    (P : C → ℝ) (i : C) : Measurable (profileRate word s ρ tr low high P i) := by
  unfold profileRate
  refine Measurable.add (measurable_const.mul
    (measurable_const.indicator measurableSet_Ioc)) (Finset.measurable_sum _ fun k _ ↦ ?_)
  split_ifs
  · exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc).sub
      (measurable_const.indicator measurableSet_Ioc))
  · exact measurable_const

theorem profileRate_bound (word : Fin m → C) (s : Fin m → ℝ) (ρ tr low high : ℝ)
    (P : C → ℝ) (i : C) (t : ℝ≥0) :
    |profileRate word s ρ tr low high P i t| ≤
      |min (P i) low - P i| / |tr| + ∑ _k : Fin m, |high - min (P i) low| / |ρ| * 2 := by
  unfold profileRate
  have hind (S : Set ℝ≥0) : |S.indicator (fun _ ↦ (1 : ℝ)) t| ≤ 1 := by
    by_cases h : t ∈ S <;> simp [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_div]
    exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (abs_nonneg _)) (hind _))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · rw [abs_mul, abs_div]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) (abs_nonneg _))
      refine (abs_sub _ _).trans ?_
      linarith [hind (Ioc (s k).toNNReal (s k + ρ).toNNReal),
        hind (Ioc (s k + ρ).toNNReal (s k + 2 * ρ).toNNReal)]
    · simp only [abs_zero]
      positivity

/-- **The rate integrates to the profile** from time zero, for every output. -/
theorem profileRate_integral (word : Fin m → C) (s : Fin m → ℝ) {ρ tr low high : ℝ}
    (P : C → ℝ) (i : C) (hρ : 0 < ρ) (htr : 0 < tr) (hs : ∀ k, 0 ≤ s k) (t : ℝ≥0) :
    (∫ u in Ioc (0 : ℝ≥0) t, profileRate word s ρ tr low high P i u ∂timeMeasure) =
      profile word s ρ tr low high P i t := by
  have hfin : ∀ a b : ℝ≥0, IntegrableOn ((Ioc a b).indicator (fun _ ↦ (1 : ℝ)))
      (Ioc (0 : ℝ≥0) t) timeMeasure := by
    intro a b
    refine Measure.integrableOn_of_bounded (M := 1) ?_
      (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    · rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top
    · by_cases h : u ∈ Ioc a b <;> simp [h]
  unfold profileRate profile
  rw [integral_add ((hfin _ _).const_mul _) (integrable_finsetSum _ fun k _ ↦ by
      split_ifs
      · exact ((hfin _ _).sub (hfin _ _)).const_mul _
      · exact integrable_zero _ _ _),
    integral_const_mul, integral_indicator_Ioc, integral_finsetSum _ fun k _ ↦ by
      split_ifs
      · exact ((hfin _ _).sub (hfin _ _)).const_mul _
      · exact integrable_zero _ _ _]
  congr 1
  · rw [NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ htr.le, div_mul_eq_mul_div, mul_div_assoc,
      show max 0 (min (t : ℝ) tr) = max 0 (min (t : ℝ) (0 + tr) - 0) by ring_nf,
      clamp_ramp htr, sub_zero]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [integral_const_mul, integral_sub (hfin _ _) (hfin _ _), integral_indicator_Ioc,
        integral_indicator_Ioc, Real.coe_toNNReal _ (hs k),
        Real.coe_toNNReal _ (by linarith [hs k]), Real.coe_toNNReal _ (by linarith [hs k]),
        tent, div_mul_eq_mul_div, mul_div_assoc, sub_div, clamp_ramp hρ,
        show s k + 2 * ρ = s k + ρ + ρ by ring, clamp_ramp hρ, sub_sub]
    · simp

end
end MindFormal.A907OutputSupport
