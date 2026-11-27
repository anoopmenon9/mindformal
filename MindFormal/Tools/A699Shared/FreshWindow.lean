import MindFormal.Tools.A699Shared.EventContinuousBound
import MindFormal.Tools.StoppedWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

/-- Conditional excursion estimates for the original common-filtration
integral on a fresh stopping-time window. The predictable event window
and its bracket are constructed from the original rows. No completeness,
constant norm, or independence of the future loading is required. -/
theorem event_continuous_abs_bound (hB : BrownianFiltration μ ℱ B)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {A : Set Ω} (hA : MeasurableSet A)
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, f j (s, ω) = 0) {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ≤
      2 * Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
  have hpos := event_continuous_exp_bound hB hH f hA hoff (σ := 1) (by simp) ha hV
  have hneg := event_continuous_exp_bound hB hH f hA hoff (σ := -1) (by simp) ha hV
  have hsub : {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ⊆
      {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ 1 * itoVecCont B T f t ω) ∧
        sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ∪
      {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ -1 * itoVecCont B T f t ω) ∧
        sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} := by
    rintro ω ⟨hA, ⟨t, ht, ha⟩, hQ⟩
    rcases le_or_gt 0 (itoVecCont B T f t ω) with h | h
    · exact Or.inl ⟨hA, ⟨t, ht, by rwa [one_mul, ← abs_of_nonneg h]⟩, hQ⟩
    · exact Or.inr ⟨hA, ⟨t, ht, by rwa [neg_one_mul, ← abs_of_neg h]⟩, hQ⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hpos hneg).trans_eq (by ring)))

theorem fresh_window_exp_bound (hB : BrownianFiltration μ ℱ B)
    {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ υ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hυ : IsStoppingTime ℱ υ) (hτυ : τ ≤ υ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ≤ T, a ≤ |stoppedProcess (itoVecCont B T f) υ t ω -
      stoppedProcess (itoVecCont B T f) τ t ω|) ∧
      sqIntegral T (fun z j ↦ eventWindowLoading hτ hυ hA f j z) ω ≤ ENNReal.ofReal V} ≤
      2 * Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
  have hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, eventWindowLoading hτ hυ hA f j (s, ω) = 0 := by
    filter_upwards [ae_eventWindowLoading_time f hτ hυ hA] with ω hω hnot
    filter_upwards [hω] with s hs j
    rw [hs j, ite_eq_right (fun h ↦ hnot h.1)]
  have hb := event_continuous_abs_bound hB (le_refl T)
    (eventWindowLoading hτ hυ hA f) (hτ.measurableSpace_le _ hA) hoff ha hV
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [itoVecCont_eventWindow hB f hτ hυ hτυ hA] with ω hi hω
  refine ⟨hω.1, ?_, hω.2.2⟩
  obtain ⟨t, ht, ha⟩ := hω.2.1
  refine ⟨t, ht, ?_⟩
  rw [hi t, Set.indicator_of_mem hω.1]
  exact ha

theorem fresh_duration_exp_bound (hB : BrownianFiltration μ ℱ B)
    {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (h : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ≤ T,
      a ≤ |stoppedProcess (itoVecCont B T f) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (itoVecCont B T f) τ t ω|) ∧
      sqIntegral T (fun z j ↦ eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA f j z)
        ω ≤ ENNReal.ofReal V} ≤
      2 * Real.exp (-a ^ 2 / (2 * V)) * μ.real A :=
  fresh_window_exp_bound hB f hτ (isStoppingTime_add_const hτ h)
    (stoppingTime_le_add τ h) hA ha hV

end
end MindFormal.A699Shared
