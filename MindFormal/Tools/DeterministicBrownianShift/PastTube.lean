import MindFormal.Tools.DeterministicBrownianShift.ConditionalTube
set_option linter.style.header false

/-! Translated preparation events measurable at their deterministic
terminal time. This keeps subsequent Brownian increments independent of
the preparation, without conditioning on a future spontaneous winner. -/
namespace MindFormal.DeterministicBrownianShift.Joint
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : J → ℝ≥0 → Ω → ℝ}

omit [MeasurableSpace Ω] [Finite J] in
def pastShiftedGrid (B : J → ℝ≥0 → Ω → ℝ) (H : ℝ≥0)
    (s : J → ℝ) (h : J → ℝ → ℝ) (b : ℝ) : Set Ω :=
  {ω | ∀ j, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ H →
    |s j * B j (Real.toNNReal (q : ℝ)) ω - h j q| ≤ b}

/-- All countable evaluations in the preparation event lie at or
before H, so adaptedness proves measurability in the entering information. -/
theorem pastShiftedGrid_measurable (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (s : J → ℝ) (h : J → ℝ → ℝ) (b : ℝ) :
    MeasurableSet[ℱ H] (pastShiftedGrid B H s h b) := by
  let := Fintype.ofFinite J
  let : MeasurableSpace Ω := ℱ H
  simp only [pastShiftedGrid, ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro hqH
  have ht : Real.toNNReal (q : ℝ) ≤ H := (Real.toNNReal_le_iff_le_coe).mpr hqH
  have hm : Measurable (fun ω ↦ B j (Real.toNNReal (q : ℝ)) ω) :=
    BrownianFiltration.measurable_le (mΩ := mΩ) hB j ht
  exact measurableSet_le ((hm.const_mul (s j)).sub_const (h j q)).abs measurable_const

omit [MeasurableSpace Ω] [Finite J] in
/-- A strict complete tube is contained in the measurable closed grid
event. This direction needs no source continuity or modified process. -/
theorem strictTube_pastShiftedGrid (H : ℝ≥0) (s : J → ℝ)
    (h : J → ℝ → ℝ) (b : ℝ) :
    {ω | ∀ j, ∀ t ≤ H, |s j * B j t ω - h j (t : ℝ)| < b} ⊆
      pastShiftedGrid B H s h b := by
  intro ω hω j q hq0 hqH
  have ht : Real.toNNReal (q : ℝ) ≤ H := (Real.toNNReal_le_iff_le_coe).mpr hqH
  simpa only [Real.coe_toNNReal _ hq0] using (hω j _ ht).le

/-- On a single common source-version event, the past grid gives
the complete closed tube, including its right endpoint. The center's
continuity is an analytical input, constructed for the CT1 controls. -/
theorem pastShiftedGrid_allTime_ae (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (s : J → ℝ) (h : J → ℝ → ℝ)
    (hc : ∀ j, Continuous (h j)) (b : ℝ) :
    ∀ᵐ ω ∂μ, ω ∈ pastShiftedGrid B H s h b →
      ∀ j, ∀ t ≤ H, |s j * B j t ω - h j (t : ℝ)| ≤ b := by
  filter_upwards [common_source_version hB] with ω hv hgrid
  let f : J → ℝ≥0 → ℝ := fun j t ↦ s j * continuousSource hB j t ω - h j t
  have hf : ∀ j, Continuous (f j) := by
    intro j
    exact ((continuousSource_continuous hB j ω).const_mul (s j)).sub
      ((hc j).comp continuous_subtype_val)
  have hg : f ∈ rationalTube H 1 b := by
    intro j q hq0 hqH
    have hq := hgrid j q hq0 hqH
    simpa only [one_mul, f, Real.coe_toNNReal _ hq0, hv] using hq
  intro j t ht
  have hq := rationalTube_allTime hf hg j t ht
  simpa only [one_mul, f, hv] using hq

end
end MindFormal.DeterministicBrownianShift.Joint
