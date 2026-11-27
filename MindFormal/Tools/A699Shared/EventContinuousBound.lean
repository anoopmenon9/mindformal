import MindFormal.Tools.A699Shared.EventGridBound
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

theorem event_rational_exp_bound (hB : BrownianFiltration μ ℱ B)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {A : Set Ω} (hA : MeasurableSet A)
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, f j (s, ω) = 0)
    {σ a V : ℝ} (hσ : |σ| = 1) (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ q : ℚ, a ≤ σ * itoVecCont B T f (rationalGridTime H q) ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ≤
      Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
  let E := fun s : Finset ℚ ↦ {ω | ω ∈ A ∧
    (∃ q ∈ s, a ≤ σ * itoVecCont B T f (rationalGridTime H q) ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V}
  have hd : Directed (· ⊆ ·) E := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro ω ⟨hA, ⟨q, hq, h⟩, hQ⟩
      exact ⟨hA, ⟨q, Finset.mem_union_left t hq, h⟩, hQ⟩
    · rintro ω ⟨hA, ⟨q, hq, h⟩, hQ⟩
      exact ⟨hA, ⟨q, Finset.mem_union_right s hq, h⟩, hQ⟩
  have hu : {ω | ω ∈ A ∧ (∃ q : ℚ, a ≤ σ * itoVecCont B T f (rationalGridTime H q) ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} = ⋃ s, E s := by
    ext ω
    constructor
    · rintro ⟨hA, ⟨q, hq⟩, hQ⟩
      exact mem_iUnion.mpr ⟨{q}, hA, ⟨q, Finset.mem_singleton_self q, hq⟩, hQ⟩
    · intro hω
      obtain ⟨s, hA, ⟨q, _, hq⟩, hQ⟩ := mem_iUnion.mp hω
      exact ⟨hA, ⟨q, hq⟩, hQ⟩
  have hb (s : Finset ℚ) : μ.real (E s) ≤ Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
    have h := event_grid_exp_bound hB hH f hA hoff (s.image (rationalGridTime H))
      (fun t ht ↦ by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht; exact min_le_right _ _)
      hσ ha hV
    simpa only [Finset.mem_image, exists_exists_and_eq_and] using h
  rw [Measure.real, hu, hd.measure_iUnion]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply iSup_le
  intro s
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E s))]
  exact ENNReal.ofReal_le_ofReal (hb s)

/-- Conditional maximum bound for the original integral on any history
event supporting its loading. Finite grids and almost-sure continuity
remove the completion premise of the earlier stopped-hit proof. -/
theorem event_continuous_exp_bound (hB : BrownianFiltration μ ℱ B)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {A : Set Ω} (hA : MeasurableSet A)
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, f j (s, ω) = 0)
    {σ a V : ℝ} (hσ : |σ| = 1) (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ σ * itoVecCont B T f t ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ≤
      Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
  have hc : Continuous (fun b : ℝ ↦ Real.exp (-b ^ 2 / (2 * V)) * μ.real A) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt.tendsto (s := Iio a))
  filter_upwards [Ioo_mem_nhdsLT ha] with b hb
  have hsub : {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ σ * itoVecCont B T f t ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ≤ᵐ[μ]
    {ω | ω ∈ A ∧ (∃ q : ℚ, b ≤ σ * itoVecCont B T f (rationalGridTime H q) ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} := by
    filter_upwards [(itoVecCont_spec hB T f).1] with ω hω
    rintro ⟨hA, ⟨t, ht, hat⟩, hQ⟩
    obtain ⟨q, hq⟩ := (continuous_crossing_rational_grid (hω.const_mul σ) H b).mp
      ⟨t, ht, hb.2.trans_le hat⟩
    exact ⟨hA, ⟨q, hq.le⟩, hQ⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (event_rational_exp_bound hB hH f hA hoff hσ hb.1 hV)

end
end MindFormal.A699Shared
