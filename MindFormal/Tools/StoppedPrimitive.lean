import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
set_option linter.style.header false

/-! Differentiation of the expectation of a stopped drift integral. The
stop is allowed to approach zero over the sample space; positivity is only
pathwise, and domination comes from the stopped neighbourhood. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem stoppedPrimitive_measurable {f : ℝ → Ω → ℝ}
    (hf : Measurable (Function.uncurry f)) {τ : Ω → ℝ} (hτ : Measurable τ) (t : ℝ) :
    StronglyMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..min t (τ ω), f s ω) := by
  classical
  have hm : Measurable (fun p : Ω × ℝ ↦ f p.2 p.1) := hf.comp measurable_swap
  have ha : MeasurableSet {p : Ω × ℝ | 0 < p.2 ∧ p.2 ≤ min t (τ p.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.min (hτ.comp measurable_fst)))
  have hb : MeasurableSet {p : Ω × ℝ | min t (τ p.1) < p.2 ∧ p.2 ≤ 0} :=
    (measurableSet_lt (measurable_const.min (hτ.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hma : Measurable (fun p : Ω × ℝ ↦
      if 0 < p.2 ∧ p.2 ≤ min t (τ p.1) then f p.2 p.1 else 0) :=
    hm.ite ha measurable_const
  have hmb : Measurable (fun p : Ω × ℝ ↦
      if min t (τ p.1) < p.2 ∧ p.2 ≤ 0 then f p.2 p.1 else 0) :=
    hm.ite hb measurable_const
  have h1 := hma.stronglyMeasurable.integral_prod_right' (ν := volume)
  have h2 := hmb.stronglyMeasurable.integral_prod_right' (ν := volume)
  convert h1.sub h2 using 1
  funext ω
  rw [intervalIntegral, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  simp only [Set.indicator, Set.mem_Ioc, Pi.sub_apply]

theorem stoppedPrimitive_lipschitz {f : ℝ → ℝ} (hf : Continuous f)
    (τ : ℝ) (K : ℝ≥0) (hb : ∀ s ≤ τ, ‖f s‖ ≤ K) :
    LipschitzWith K (fun t ↦ ∫ s in (0 : ℝ)..min t τ, f s) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  rw [Real.dist_eq, ← Real.norm_eq_abs,
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  have hi : ‖∫ s in min u τ..min t τ, f s‖ ≤ K * |min t τ - min u τ| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hb s (hs.2.trans (max_le (min_le_right _ _) (min_le_right _ _)))
  exact hi.trans (mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using (LipschitzWith.id.min_const τ).dist_le_mul t u)
    K.coe_nonneg)

theorem stoppedPrimitive_derivative {f : ℝ → ℝ} (hf : Continuous f)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..min t τ, f s) (f 0) 0 := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 0) hf.stronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hτ] with t ht
  rw [min_eq_left ht.le]

theorem stoppedPrimitive_mean_derivative {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → Ω → ℝ} (hf : Measurable (Function.uncurry f))
    (hc : ∀ ω, Continuous fun t ↦ f t ω) {τ : Ω → ℝ} (hτ : Measurable τ)
    (hpos : ∀ᵐ ω ∂μ, 0 < τ ω) (K : ℝ≥0)
    (hb : ∀ᵐ ω ∂μ, ∀ s ≤ τ ω, ‖f s ω‖ ≤ K) :
    Integrable (f 0) μ ∧ HasDerivAt
      (fun t ↦ ∫ ω, (∫ s in (0 : ℝ)..min t (τ ω), f s ω) ∂μ)
      (∫ ω, f 0 ω ∂μ) 0 := by
  apply hasDerivAt_integral_of_dominated_loc_of_lip (s := univ)
    (bound := fun _ ↦ (K : ℝ)) (by simp)
  · exact Eventually.of_forall fun t ↦
      (stoppedPrimitive_measurable hf hτ t).aestronglyMeasurable
  · apply (integrable_const (0 : ℝ)).congr
    filter_upwards [hpos] with ω hω
    simp [min_eq_left hω.le]
  · exact (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [hb] with ω hω
    simpa using (stoppedPrimitive_lipschitz (hc ω) (τ ω) K hω).lipschitzOnWith
      (s := univ)
  · exact integrable_const _
  · exact hpos.mono fun ω hω ↦ stoppedPrimitive_derivative (hc ω) hω

end
end MindFormal
