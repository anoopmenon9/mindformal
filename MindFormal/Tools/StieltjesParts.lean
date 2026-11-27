import MathFin.Foundations.ItoIntegralRiemannBridge
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
set_option linter.style.header false

/-!
Pathwise summation by parts with one continuous finite-variation factor and one continuous
path. The second path need not have finite variation. Right-endpoint sums converge against the
finite vector measure associated with the first factor.
-/

namespace MindFormal.StieltjesParts
noncomputable section
open MeasureTheory Filter Topology
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian MathFin.ItoIntegralRiemannBridge
open scoped NNReal ENNReal

def rightStep (T : ℝ≥0) (g : ℝ≥0 → ℝ) (n : ℕ) : ℝ≥0 → ℝ :=
  fun s ↦ ∑ k ∈ Finset.range n,
    (Set.Ioc (unifPart T n k) (unifPart T n (k + 1))).indicator
      (fun _ ↦ g (unifPart T n (k + 1))) s

theorem rightStep_eq_zero (T : ℝ≥0) (g : ℝ≥0 → ℝ) (n : ℕ) {s : ℝ≥0}
    (hs : s ∉ Set.Ioc 0 T) : rightStep T g n s = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  apply Set.indicator_of_notMem
  intro hmem
  exact hs ⟨bot_le.trans_lt hmem.1,
    hmem.2.trans (unifPart_le_T (Finset.mem_range.mp hk))⟩

theorem norm_rightStep_le (T : ℝ≥0) (g : ℝ≥0 → ℝ) {C : ℝ}
    (hC : ∀ s ∈ Set.Icc 0 T, ‖g s‖ ≤ C) (n : ℕ) (s : ℝ≥0) : ‖rightStep T g n s‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, bot_le⟩)
  by_cases hs : s ∈ Set.Ioc 0 T
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [rightStep] using hC0
    · obtain ⟨k, hk, hval, _⟩ := cell_collapse T n hn s hs (fun k ↦ g (unifPart T n (k + 1)))
      change ‖∑ k ∈ Finset.range n, _‖ ≤ C
      rw [hval]
      exact hC _ ⟨bot_le, unifPart_le_T hk⟩
  · simpa [rightStep_eq_zero T g n hs] using hC0

theorem measurable_rightStep (T : ℝ≥0) (g : ℝ≥0 → ℝ) (n : ℕ) :
    Measurable (rightStep T g n) := by
  apply Finset.measurable_sum
  intro k _
  exact measurable_const.indicator measurableSet_Ioc

theorem tendsto_rightStep (T : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hg : ContinuousOn g (Set.Icc 0 T)) (s : ℝ≥0) :
    Tendsto (fun n ↦ rightStep T g n s) atTop (𝓝 ((Set.Ioc 0 T).indicator g s)) := by
  by_cases hs : s ∈ Set.Ioc 0 T
  · rw [Set.indicator_of_mem hs, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.mp (hg s ⟨hs.1.le, hs.2⟩) ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (T : ℝ) / δ)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 0 < n := one_pos.trans_le ((le_max_right _ _).trans hn)
    obtain ⟨k, hk, hval, hclose⟩ := cell_collapse T n hn1 s hs
      (fun k ↦ g (unifPart T n (k + 1)))
    change dist (∑ k ∈ Finset.range n, _) (g s) < ε
    rw [hval]
    apply hδg ⟨bot_le, unifPart_le_T hk⟩
    rw [NNReal.dist_eq]
    have hgap : (unifPart T n (k + 1) : ℝ) - unifPart T n k = (T : ℝ) / n := by
      simp only [unifPart]
      push_cast
      ring
    have hdist : |(unifPart T n (k + 1) : ℝ) - s| ≤ 2 * (T : ℝ) / n := by
      calc
        _ = |((unifPart T n (k + 1) : ℝ) - unifPart T n k) +
            ((unifPart T n k : ℝ) - s)| := by congr 1; ring
        _ ≤ |(unifPart T n (k + 1) : ℝ) - unifPart T n k| +
            |(unifPart T n k : ℝ) - s| := abs_add_le _ _
        _ ≤ 2 * (T : ℝ) / n := by
          rw [hgap, abs_of_nonneg (by positivity)]
          calc
            _ ≤ (T : ℝ) / n + (T : ℝ) / n := add_le_add_right hclose _
            _ = _ := by ring
    refine hdist.trans_lt ?_
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn1), mul_comm]
    simpa [mul_comm] using
      (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hn)))
  · simp only [rightStep_eq_zero T g _ hs, Set.indicator_of_notMem hs]
    exact tendsto_const_nhds

/-- Ordinary pathwise integral against the vector measure associated with a finite-variation
factor. Only the factor, not the path being integrated, has to have finite variation. -/
def integral (w : ℝ≥0 → ℝ) (hw : BoundedVariationOn w Set.univ) (g : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  ∫ᵛ s in Set.Ioc 0 T, g s ∂[ContinuousLinearMap.mul ℝ ℝ; hw.vectorMeasure]

theorem integral_rightStep (T : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w Set.univ) (hc : Continuous w) (n : ℕ) :
    (∫ᵛ s, rightStep T g n s ∂[ContinuousLinearMap.mul ℝ ℝ; hw.vectorMeasure]) =
      ∑ k ∈ Finset.range n, g (unifPart T n (k + 1)) *
        (w (unifPart T n (k + 1)) - w (unifPart T n k)) := by
  simp only [rightStep]
  rw [VectorMeasure.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [VectorMeasure.integral_indicator_const _ measurableSet_Ioc,
      hw.vectorMeasure_Ioc (unifPart_mono T n (Nat.le_succ k)),
      (hc.continuousAt.continuousWithinAt).rightLim_eq,
      (hc.continuousAt.continuousWithinAt).rightLim_eq]
    rfl
  · intro k _
    exact (integrable_const _).indicator measurableSet_Ioc

theorem tendsto_right_sums (T : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w Set.univ) (hc : Continuous w)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, g (unifPart T n (k + 1)) *
      (w (unifPart T n (k + 1)) - w (unifPart T n k))) atTop (𝓝 (integral w hw g T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hlim := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := hw.vectorMeasure) (B := ContinuousLinearMap.mul ℝ ℝ) (fun _ ↦ C)
    (fun n ↦ (measurable_rightStep T g n).aestronglyMeasurable) (integrable_const C)
    (fun n ↦ Eventually.of_forall (norm_rightStep_le T g hC n))
    (Eventually.of_forall (tendsto_rightStep T g hg))
  simp_rw [integral_rightStep T w g hw hc,
    VectorMeasure.integral_indicator measurableSet_Ioc] at hlim
  exact hlim

theorem sum_parts (u v : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, u k * (v (k + 1) - v k) = u n * v n - u 0 * v 0 -
      ∑ k ∈ Finset.range n, v (k + 1) * (u (k + 1) - u k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- **Pathwise integration by parts as a limit of left-endpoint sums.** The integrator `g`
is merely continuous; the multiplying factor `w` is continuous and has finite variation. -/
theorem tendsto_left_sums (T : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w Set.univ) (hc : Continuous w)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, w (unifPart T n k) *
      (g (unifPart T n (k + 1)) - g (unifPart T n k))) atTop
      (𝓝 (w T * g T - w 0 * g 0 - integral w hw g T)) := by
  have h := (tendsto_const_nhds (x := w T * g T - w 0 * g 0)).sub
    (tendsto_right_sums T w g hw hc hg)
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [sum_parts (fun k ↦ w (unifPart T n k)) (fun k ↦ g (unifPart T n k))]
  simp [unifPart, hn]

/-- A factor with finite variation on `[0,T]` becomes globally of finite variation when
held constant after `T`. No behavior after the working horizon is assumed. -/
theorem boundedVariation_clamp (T : ℝ≥0) {w : ℝ≥0 → ℝ}
    (hw : BoundedVariationOn w (Set.Icc 0 T)) :
    BoundedVariationOn (fun t ↦ w (min t T)) Set.univ := by
  apply ne_top_of_le_ne_top hw
  exact eVariationOn.comp_le_of_monotoneOn w (fun t ↦ min t T)
    (fun _ _ _ _ h ↦ min_le_min_right T h) (fun _ _ ↦ ⟨bot_le, min_le_right _ _⟩)

/-- The finite-horizon Stieltjes integral. Its factor needs finite variation only on `[0,T]`;
as usual the integral is totalized by zero when this condition fails. -/
def localIntegral (T : ℝ≥0) (w g : ℝ≥0 → ℝ) : ℝ := by
  classical
  exact if hw : BoundedVariationOn w (Set.Icc 0 T) then
    integral (fun t ↦ w (min t T)) (boundedVariation_clamp T hw) g T else 0

theorem tendsto_left_sums_local (T : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w (Set.Icc 0 T)) (hc : ContinuousOn w (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, w (unifPart T n k) *
      (g (unifPart T n (k + 1)) - g (unifPart T n k))) atTop
      (𝓝 (w T * g T - w 0 * g 0 - localIntegral T w g)) := by
  have hc' : Continuous (fun t ↦ w (min t T)) :=
    hc.comp_continuous (continuous_id.min continuous_const) (fun t ↦ ⟨bot_le, min_le_right _ _⟩)
  have h := tendsto_left_sums T (fun t ↦ w (min t T)) g (boundedVariation_clamp T hw) hc' hg
  simp only [min_self, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)] at h
  rw [localIntegral, dite_eq_left hw]
  convert h using 1
  funext n
  apply Finset.sum_congr rfl
  intro k hk
  rw [min_eq_left (unifPart_le_T (Finset.mem_range.mp hk).le)]

theorem localIntegral_congr (T : ℝ≥0) {w v : ℝ≥0 → ℝ} (g : ℝ≥0 → ℝ)
    (h : Set.EqOn w v (Set.Icc 0 T)) : localIntegral T w g = localIntegral T v g := by
  classical
  have heq : (fun t ↦ w (min t T)) = fun t ↦ v (min t T) :=
    funext fun t ↦ h ⟨bot_le, min_le_right _ _⟩
  have hv : BoundedVariationOn w (Set.Icc 0 T) ↔ BoundedVariationOn v (Set.Icc 0 T) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr h]
  by_cases hw : BoundedVariationOn w (Set.Icc 0 T)
  · simp only [localIntegral, dite_eq_left hw, dite_eq_left (hv.mp hw)]
    congr 1
  · simp only [localIntegral, dite_eq_right hw, dite_eq_right (mt hv.mpr hw)]

theorem tendsto_right_sums_local (T : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w (Set.Icc 0 T)) (hc : ContinuousOn w (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, g (unifPart T n (k + 1)) *
      (w (unifPart T n (k + 1)) - w (unifPart T n k))) atTop (𝓝 (localIntegral T w g)) := by
  have hc' : Continuous (fun t ↦ w (min t T)) :=
    hc.comp_continuous (continuous_id.min continuous_const) (fun t ↦ ⟨bot_le, min_le_right _ _⟩)
  have h := tendsto_right_sums T (fun t ↦ w (min t T)) g (boundedVariation_clamp T hw) hc' hg
  rw [localIntegral, dite_eq_left hw]
  convert h using 1
  funext n
  apply Finset.sum_congr rfl
  intro k hk
  rw [min_eq_left (unifPart_le_T (Finset.mem_range.mp hk).le),
    min_eq_left (unifPart_le_T (Finset.mem_range.mp hk))]

end
end MindFormal.StieltjesParts
