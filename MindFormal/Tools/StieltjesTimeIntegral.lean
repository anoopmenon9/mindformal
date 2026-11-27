import MindFormal.Tools.StieltjesParts
import MindFormal.Tools.PredictableVersion
set_option linter.style.header false

/-! The Stieltjes correction for an absolutely continuous factor is its ordinary time integral.
The primitive relation is stated by increments on subintervals; it is then derived below from
the fundamental theorem of calculus for real-time factors. -/

namespace MindFormal.StieltjesParts
noncomputable section
open MeasureTheory Filter Topology
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.QuadraticVariationL2
open MathFin.ItoIntegralBrownian
open scoped NNReal ENNReal

theorem integral_rightStep_mul (T : ℝ≥0) (g v : ℝ≥0 → ℝ)
    (hv : IntegrableOn v (Set.Ioc 0 T) timeMeasure) (n : ℕ) :
    (∫ s, rightStep T g n s * v s ∂timeMeasure_T T) =
      ∑ k ∈ Finset.range n, g (unifPart T n (k + 1)) *
        ∫ s in Set.Ioc (unifPart T n k) (unifPart T n (k + 1)), v s ∂timeMeasure := by
  have hcell (k : ℕ) : (fun s ↦
      (Set.Ioc (unifPart T n k) (unifPart T n (k + 1))).indicator
        (fun _ ↦ g (unifPart T n (k + 1))) s * v s) =
      (Set.Ioc (unifPart T n k) (unifPart T n (k + 1))).indicator
        (fun s ↦ g (unifPart T n (k + 1)) * v s) := by
    funext s
    by_cases hs : s ∈ Set.Ioc (unifPart T n k) (unifPart T n (k + 1)) <;> simp [hs]
  simp only [rightStep, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    have hsub : Set.Ioc (unifPart T n k) (unifPart T n (k + 1)) ⊆ Set.Ioc 0 T :=
      fun s hs ↦ ⟨bot_le.trans_lt hs.1,
        hs.2.trans (unifPart_le_T (Finset.mem_range.mp hk))⟩
    rw [hcell k, integral_indicator measurableSet_Ioc, timeMeasure_T,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub, integral_const_mul]
  · intro k _
    rw [hcell k]
    exact (hv.const_mul _).indicator measurableSet_Ioc

theorem tendsto_integral_rightStep_mul (T : ℝ≥0) (g v : ℝ≥0 → ℝ)
    (hg : ContinuousOn g (Set.Icc 0 T)) (hv : IntegrableOn v (Set.Ioc 0 T) timeMeasure) :
    Tendsto (fun n ↦ ∫ s, rightStep T g n s * v s ∂timeMeasure_T T) atTop
      (𝓝 (∫ s in Set.Ioc 0 T, g s * v s ∂timeMeasure)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hsupp : ∀ᵐ s ∂timeMeasure_T T, s ∈ Set.Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  refine tendsto_integral_of_dominated_convergence (fun s ↦ C * ‖v s‖)
    (fun n ↦ (measurable_rightStep T g n).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (hv.norm.const_mul C) (fun n ↦ Eventually.of_forall fun s ↦ ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_rightStep_le T g hC n s) (norm_nonneg _)
  · filter_upwards [hsupp] with s hs
    have h := (tendsto_rightStep T g hg s).mul_const (v s)
    simpa only [Set.indicator_of_mem hs] using h

/-- **Ordinary-integral form of the Stieltjes correction.** If `dw = v dt` on the horizon,
then `∫ g dw = ∫ g v dt` for every continuous `g`, including a continuous Itô path. -/
theorem localIntegral_eq_timeIntegral (T : ℝ≥0) (w g v : ℝ≥0 → ℝ)
    (hw : BoundedVariationOn w (Set.Icc 0 T)) (hc : ContinuousOn w (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T)) (hv : IntegrableOn v (Set.Ioc 0 T) timeMeasure)
    (hinc : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → w b - w a = ∫ s in Set.Ioc a b, v s ∂timeMeasure) :
    localIntegral T w g = ∫ s in Set.Ioc 0 T, g s * v s ∂timeMeasure := by
  have h₁ := tendsto_right_sums_local T w g hw hc hg
  have h₂ := tendsto_integral_rightStep_mul T g v hg hv
  have heq (n : ℕ) : (∑ k ∈ Finset.range n, g (unifPart T n (k + 1)) *
      (w (unifPart T n (k + 1)) - w (unifPart T n k))) =
      ∫ s, rightStep T g n s * v s ∂timeMeasure_T T := by
    rw [integral_rightStep_mul T g v hv n]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hinc _ _ (unifPart_mono T n (Nat.le_succ k)) (unifPart_le_T (Finset.mem_range.mp hk))]
  exact tendsto_nhds_unique ((Filter.tendsto_congr heq).mp h₁) h₂

/-- The time measure on any nonnegative interval agrees with the real interval integral. -/
theorem setIntegral_timeMeasure_eq_interval (v : ℝ → ℝ) {a b : ℝ≥0} (hab : a ≤ b) :
    (∫ s in Set.Ioc a b, v s ∂timeMeasure) = ∫ x in (a : ℝ)..(b : ℝ), v x := by
  have he := measurableEmbedding_nnrealCoe
  have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc a b = Set.Ioc (a : ℝ) b := by
    ext x
    constructor
    · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
      exact ⟨by exact_mod_cast hay, by exact_mod_cast hyb⟩
    · rintro ⟨hax, hxb⟩
      have hx : 0 ≤ x := a.coe_nonneg.trans hax.le
      exact ⟨⟨x, hx⟩, ⟨by exact_mod_cast hax, by exact_mod_cast hxb⟩, rfl⟩
  rw [intervalIntegral.integral_of_le (show (a : ℝ) ≤ b from hab), timeMeasure,
    he.restrict_comap, himg, ← he.integral_map]
  have hs : Set.range NNReal.toReal ∩ Set.Ioc (a : ℝ) b = Set.Ioc (a : ℝ) b :=
    Set.inter_eq_right.mpr fun x hx ↦ ⟨⟨x, a.coe_nonneg.trans hx.1.le⟩, rfl⟩
  rw [he.map_comap, Measure.restrict_restrict he.measurableSet_range, hs]

/-- Continuous derivatives give exactly the path regularity required by the finite-variation
tool, on the horizon alone. -/
theorem regularity_of_hasDerivAt (T : ℝ≥0) (w v : ℝ → ℝ)
    (hv : ContinuousOn v (Set.Icc 0 (T : ℝ)))
    (hd : ∀ x ∈ Set.Icc 0 (T : ℝ), HasDerivAt w (v x) x) :
    ContinuousOn (fun t : ℝ≥0 ↦ w t) (Set.Icc 0 T) ∧
      BoundedVariationOn (fun t : ℝ≥0 ↦ w t) (Set.Icc 0 T) := by
  have hmap : Set.MapsTo NNReal.toReal (Set.Icc 0 T) (Set.Icc 0 (T : ℝ)) :=
    fun t ht ↦ ⟨t.coe_nonneg, ht.2⟩
  have hwc : ContinuousOn w (Set.Icc 0 (T : ℝ)) :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  refine ⟨hwc.comp NNReal.continuous_coe.continuousOn hmap, ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hL : LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ w (Set.Icc 0 (T : ℝ)) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx ↦ (hd x hx).hasDerivWithinAt) (fun x hx ↦ by
        change ‖v x‖ ≤ max C 0
        exact (hC x hx).trans (le_max_left _ _))
  have hid : BoundedVariationOn NNReal.toReal (Set.Icc 0 T) :=
    (show MonotoneOn NNReal.toReal (Set.Icc 0 T) from fun _ _ _ _ h ↦ h).boundedVariationOn
      (C := (T : ℝ)) (fun t ht ↦ by
        rw [abs_of_nonneg t.coe_nonneg]
        exact_mod_cast ht.2)
  exact hL.comp_boundedVariationOn hmap hid

/-- **C¹ time-integral form**, with continuity and finite variation derived from the derivative.
This is the form used by exponential integrating factors and the native trace discount. -/
theorem localIntegral_eq_intervalIntegral_of_hasDerivAt (T : ℝ≥0) (w v : ℝ → ℝ)
    (g : ℝ≥0 → ℝ) (hv : ContinuousOn v (Set.Icc 0 (T : ℝ)))
    (hd : ∀ x ∈ Set.Icc 0 (T : ℝ), HasDerivAt w (v x) x)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    localIntegral T (fun t ↦ w t) g = ∫ x in (0 : ℝ)..(T : ℝ), g x.toNNReal * v x := by
  have hreg := regularity_of_hasDerivAt T w v hv hd
  have hvc : ContinuousOn (fun t : ℝ≥0 ↦ v t) (Set.Icc 0 T) :=
    hv.comp NNReal.continuous_coe.continuousOn (fun t ht ↦ ⟨t.coe_nonneg, ht.2⟩)
  rw [localIntegral_eq_timeIntegral T (fun t ↦ w t) g (fun t ↦ v t) hreg.2 hreg.1 hg
    (hvc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_]
  · rw [setIntegral_Ioc_timeMeasure]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := (Set.uIcc_of_le T.coe_nonneg ▸ hx).1
    simp only [Real.toNNReal_of_nonneg hx0, NNReal.coe_mk]
  · intro a b hab hbT
    rw [setIntegral_timeMeasure_eq_interval v hab]
    symm
    have hsub : Set.uIcc (a : ℝ) b ⊆ Set.Icc 0 (T : ℝ) := by
      rw [Set.uIcc_of_le (show (a : ℝ) ≤ b from hab)]
      exact Set.Icc_subset_Icc a.coe_nonneg hbT
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hd x (hsub hx)) (hv.mono hsub).intervalIntegrable

end
end MindFormal.StieltjesParts
