import MindFormal.Tools.A699Shared.FreshWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

theorem row_bound_sections {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {G : ℝ} (hf : ∀ᵐ z ∂predMeasure ℱ μ T, ∑ j, (f j z) ^ 2 ≤ G ^ 2) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 T), ∑ j, (f j (s, ω)) ^ 2 ≤ G ^ 2 := by
  apply ae_ae_of_ae_predMeasure _ hf
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact measurableSet_le (Finset.measurable_sum _ fun j _ ↦
    (Lp.stronglyMeasurable (f j)).measurable.pow_const 2) measurable_const

theorem event_duration_bracket {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (h : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {G : ℝ} (hf : ∀ᵐ z ∂predMeasure ℱ μ T, ∑ j, (f j z) ^ 2 ≤ G ^ 2) :
    ∀ᵐ ω ∂μ, sqIntegral T
      (fun z j ↦ eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA f j z) ω ≤
        ENNReal.ofReal (G ^ 2 * h) := by
  filter_upwards [ae_eventWindowLoading_time f hτ (isStoppingTime_add_const hτ h) hA,
    row_bound_sections f hf] with ω hw hc
  apply sqIntegral_window_le_of_path (τ ω)
  filter_upwards [hw, hc] with s hs hcap
  constructor
  · intro ht
    by_cases hω : ω ∈ A
    · simp only [hs, hω, ht.1, ht.2, and_self, ↓reduceIte]
      exact hcap
    · simp only [hs, hω, false_and, ↓reduceIte, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero]
      exact sq_nonneg G
  · intro ht j
    rw [hs j, ite_eq_right (fun h ↦ ht h.2)]

/-- A global C1 row cap yields a conditional fresh-window estimate on
the original adapted integral. Its conditional factor is the mass of
the actual stopping-time history event. -/
theorem fresh_bounded_duration (hB : BrownianFiltration μ ℱ B)
    {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (h : ℝ≥0) (hh : 0 < h)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {G a : ℝ} (hG : 0 < G) (ha : 0 < a)
    (hf : ∀ᵐ z ∂predMeasure ℱ μ T, ∑ j, (f j z) ^ 2 ≤ G ^ 2) :
    μ.real {ω | ω ∈ A ∧ ∃ t ≤ T,
      a ≤ |stoppedProcess (itoVecCont B T f) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (itoVecCont B T f) τ t ω|} ≤
      2 * Real.exp (-a ^ 2 / (2 * G ^ 2 * h)) * μ.real A := by
  have hb := fresh_duration_exp_bound hB f hτ h hA ha
    (show 0 < G ^ 2 * h by positivity)
  have hsub : {ω | ω ∈ A ∧ ∃ t ≤ T,
      a ≤ |stoppedProcess (itoVecCont B T f) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (itoVecCont B T f) τ t ω|} ≤ᵐ[μ]
    {ω | ω ∈ A ∧ (∃ t ≤ T,
      a ≤ |stoppedProcess (itoVecCont B T f) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (itoVecCont B T f) τ t ω|) ∧
      sqIntegral T (fun z j ↦ eventWindowLoading hτ (isStoppingTime_add_const hτ h) hA f j z)
        ω ≤ ENNReal.ofReal (G ^ 2 * h)} := by
    filter_upwards [event_duration_bracket f hτ h hA hf] with ω he hω
    exact ⟨hω.1, hω.2, he⟩
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
  simpa only [mul_assoc, Measure.real] using hb

end
end MindFormal.A699Shared
