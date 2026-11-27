import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pathwise continuity at a deterministic start gives a positive event
at one fixed positive horizon. The horizon and event are conclusions;
no successful local tube is supplied. -/
theorem local_positive_event (X : ℝ≥0 → Ω → E)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (hm : ∀ t, Measurable (X t))
    (x0 : E) (h0 : ∀ᵐ ω ∂μ, X 0 ω = x0)
    {radius : ℝ} (hr : 0 < radius) {Hmax : ℝ≥0} (hH : 0 < Hmax)
    (Q : Set Ω) (hQ : MeasurableSet Q) (hQa : ∀ᵐ ω ∂μ, ω ∈ Q) :
    ∃ H : ℝ≥0, 0 < H ∧ H ≤ Hmax ∧ ∃ good : Set Ω,
      MeasurableSet good ∧ 0 < μ.real good ∧ good ⊆ Q ∧
      ∀ ω ∈ good, ∀ t ≤ H, ‖X t ω - x0‖ ≤ radius := by
  let horizon (n : ℕ) : ℝ≥0 := min Hmax (1 / (n + 1))
  have hpos (n : ℕ) : 0 < horizon n := lt_min hH (by positivity)
  let path (n : ℕ) (ω : Ω) : C(Icc (0 : ℝ≥0) (horizon n), E) :=
    ⟨fun t ↦ X t ω - x0, ((hc ω).comp continuous_subtype_val).sub continuous_const⟩
  have hpath (n : ℕ) : Measurable (path n) :=
    ContinuousMap.measurable_iff_eval.mpr fun t ↦ (hm t).sub_const x0
  let S (n : ℕ) : Set Ω := Q ∩ {ω | ‖path n ω‖ ≤ radius}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    hQ.inter (measurableSet_le (hpath n).norm measurable_const)
  have covers : ∀ᵐ ω ∂μ, ∃ n, ω ∈ S n := by
    filter_upwards [h0, hQa] with ω h0 hq
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp ((hc ω).continuousAt (x := 0)) radius hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, hq, (ContinuousMap.norm_le (path n ω) hr.le).mpr ?_⟩
    intro t
    have ht : dist (t : ℝ≥0) 0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (t : ℝ≥0).coe_nonneg]
      calc
        (t : ℝ) ≤ (horizon n : ℝ) := by exact_mod_cast t.property.2
        _ ≤ 1 / ((n : ℝ) + 1) := by
          dsimp only [horizon]
          exact_mod_cast (min_le_right Hmax (1 / (n + 1) : ℝ≥0))
        _ < δ := hn
    have hh := (hb ht).le
    simpa only [path, ContinuousMap.coe_mk, h0, dist_eq_norm] using hh
  have exists_nonzero : ∃ n, μ (S n) ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz : μ (⋃ n, S n) = 0 := measure_iUnion_null hn
    have ha := (measure_eq_zero_iff_ae_notMem).mp hz
    have hf : ∀ᵐ ω ∂μ, False := by
      filter_upwards [covers, ha] with ω ⟨n, hn⟩ hnot
      exact hnot (mem_iUnion.mpr ⟨n, hn⟩)
    obtain ⟨ω, hω⟩ := hf.exists
    exact hω
  obtain ⟨n, hn⟩ := exists_nonzero
  refine ⟨horizon n, hpos n, min_le_left _ _, S n, hS n, ?_, inter_subset_left, ?_⟩
  · exact ENNReal.toReal_pos hn (measure_ne_top μ (S n))
  · intro ω hω t ht
    exact (ContinuousMap.norm_le (path n ω) hr.le).mp hω.2 ⟨t, bot_le, ht⟩

end
end MindFormal.A695LearningValue
