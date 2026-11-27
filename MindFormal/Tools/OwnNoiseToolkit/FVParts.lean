import MindFormal.Tools.OwnNoiseToolkit.FVLocality
set_option linter.style.header false

/-! Symmetric pathwise parts for continuous finite-variation paths. The
integrator remains a vector measure; no time density is postulated. -/
namespace MindFormal.OwnNoiseToolkit
noncomputable section
open MeasureTheory Filter Topology Set
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralRiemannBridge
open MathFin.ItoIntegralBrownian
open scoped NNReal ENNReal
open StieltjesParts

def leftStep (H : ℝ≥0) (g : ℝ≥0 → ℝ) (n : ℕ) (s : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range n, (Ioc (unifPart H n k) (unifPart H n (k+1))).indicator
    (fun _ ↦ g (unifPart H n k)) s

theorem leftStep_eq_zero (H : ℝ≥0) (g : ℝ≥0 → ℝ) (n : ℕ) {s : ℝ≥0}
    (hs : s ∉ Ioc 0 H) : leftStep H g n s = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  apply indicator_of_notMem
  intro hm
  exact hs ⟨bot_le.trans_lt hm.1, hm.2.trans (unifPart_le_T (Finset.mem_range.mp hk))⟩

theorem norm_leftStep_le (H : ℝ≥0) (g : ℝ≥0 → ℝ) {C : ℝ}
    (hC : ∀ s ∈ Icc 0 H, ‖g s‖ ≤ C) (n : ℕ) (s : ℝ≥0) :
    ‖leftStep H g n s‖ ≤ C := by
  have h0 := (norm_nonneg _).trans (hC 0 ⟨le_rfl, bot_le⟩)
  by_cases hs : s ∈ Ioc 0 H
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [leftStep, Finset.range_zero, Finset.sum_empty, norm_zero] using h0
    · obtain ⟨k, hk, he, _⟩ := cell_collapse H n hn s hs (fun k ↦ g (unifPart H n k))
      change ‖∑ k ∈ Finset.range n, _‖ ≤ C
      rw [he]
      exact hC _ ⟨bot_le, unifPart_le_T hk.le⟩
  · simpa only [leftStep_eq_zero H g n hs, norm_zero] using h0

theorem measurable_leftStep (H : ℝ≥0) (g : ℝ≥0 → ℝ) (n : ℕ) :
    Measurable (leftStep H g n) := by
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ioc

theorem tendsto_leftStep (H : ℝ≥0) (g : ℝ≥0 → ℝ) (hg : ContinuousOn g (Icc 0 H))
    (s : ℝ≥0) : Tendsto (fun n ↦ leftStep H g n s) atTop (𝓝 ((Ioc 0 H).indicator g s)) := by
  by_cases hs : s ∈ Ioc 0 H
  · rw [indicator_of_mem hs]
    exact tendsto_sum_indicator_unifPart H hs (hg s ⟨hs.1.le, hs.2⟩)
  · simp only [leftStep_eq_zero H g _ hs, indicator_of_notMem hs]
    exact tendsto_const_nhds

theorem integral_leftStep (H : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w univ) (hc : Continuous w) (n : ℕ) :
    (∫ᵛ s, leftStep H g n s ∂[ContinuousLinearMap.mul ℝ ℝ; hw.vectorMeasure]) =
      ∑ k ∈ Finset.range n, g (unifPart H n k) *
        (w (unifPart H n (k+1)) - w (unifPart H n k)) := by
  simp only [leftStep]
  rw [VectorMeasure.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [VectorMeasure.integral_indicator_const _ measurableSet_Ioc,
      hw.vectorMeasure_Ioc (unifPart_mono H n (Nat.le_succ k)),
      (hc.continuousAt.continuousWithinAt).rightLim_eq,
      (hc.continuousAt.continuousWithinAt).rightLim_eq]
    rfl
  · intro k _
    exact (integrable_const _).indicator measurableSet_Ioc

/-- Both endpoint conventions converge to the same genuine Stieltjes
integral for a continuous finite-variation integrator. -/
theorem tendsto_left_sums_integral (H : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w univ) (hc : Continuous w)
    (hg : ContinuousOn g (Icc 0 H)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, g (unifPart H n k) *
      (w (unifPart H n (k+1)) - w (unifPart H n k))) atTop (𝓝 (integral w hw g H)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hlim := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := hw.vectorMeasure) (B := ContinuousLinearMap.mul ℝ ℝ) (fun _ ↦ C)
    (fun n ↦ (measurable_leftStep H g n).aestronglyMeasurable) (integrable_const C)
    (fun n ↦ Eventually.of_forall (norm_leftStep_le H g hC n))
    (Eventually.of_forall (tendsto_leftStep H g hg))
  simp_rw [integral_leftStep H w g hw hc,
    VectorMeasure.integral_indicator measurableSet_Ioc] at hlim
  exact hlim

theorem tendsto_left_sums_integral_local (H : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w (Icc 0 H)) (hc : ContinuousOn w (Icc 0 H))
    (hg : ContinuousOn g (Icc 0 H)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, g (unifPart H n k) *
      (w (unifPart H n (k+1)) - w (unifPart H n k))) atTop (𝓝 (localIntegral H w g)) := by
  have hc' : Continuous (fun t ↦ w (min t H)) :=
    hc.comp_continuous (continuous_id.min continuous_const)
      (fun _ ↦ ⟨bot_le, min_le_right _ _⟩)
  have h := tendsto_left_sums_integral H (fun t ↦ w (min t H)) g
    (boundedVariation_clamp H hw) hc' hg
  rw [localIntegral, dite_eq_left hw]
  convert h using 1
  funext n
  apply Finset.sum_congr rfl
  intro k hk
  rw [min_eq_left (unifPart_le_T (Finset.mem_range.mp hk)),
    min_eq_left (unifPart_le_T (Finset.mem_range.mp hk).le)]

/-- Continuous-FV parts, retaining both genuine Stieltjes terms. -/
theorem continuous_fv_parts (H : ℝ≥0) (w g : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w (Icc 0 H)) (hcw : ContinuousOn w (Icc 0 H))
    (hg : BoundedVariationOn g (Icc 0 H)) (hcg : ContinuousOn g (Icc 0 H)) :
    localIntegral H w g = w H*g H - w 0*g 0 - localIntegral H g w := by
  have h₁ := tendsto_left_sums_integral_local H w g hw hcw hcg
  have h₂ := tendsto_left_sums_local H g w hg hcg hcw
  exact (tendsto_nhds_unique h₁ h₂).trans (by ring)

end
end MindFormal.OwnNoiseToolkit
