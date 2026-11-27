import MindFormal.Tools.ContinuousLevelHit
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- Continuity of a complete adapted path with a strict entering score gap
forces its small-time hit probabilities to zero. No path bound, stopping
record or successful event is supplied as a premise. -/
theorem short_hit_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (X : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ X)
    (hc : ∀ ω,Continuous (fun t ↦ X t ω)) (a : ℝ) (h0 : ∀ ω,X 0 ω<a) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ∃ t : ℝ≥0,t≤1/(n+1:ℝ≥0) ∧ a≤X t ω})
      atTop (𝓝 0) := by
  let E := fun n : ℕ ↦ {ω | ∃ t : ℝ≥0,t≤1/(n+1:ℝ≥0) ∧ a≤X t ω}
  have hm (n) : MeasurableSet (E n) := by
    have he : E n={ω | levelHit X a ω≤(1/(n+1:ℝ≥0):ℝ≥0)} := by
      ext ω
      exact (levelHit_le_iff (hc ω) a _).symm
    rw [he]
    exact measurableSet_le (isStoppingTime_levelHit ha hc a).measurable' measurable_const
  have hanti : Antitone E := by
    intro n m hnm ω hω
    obtain ⟨t,ht,hx⟩ := hω
    exact ⟨t,ht.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hnm)),hx⟩
  have he : (⋂ n,E n)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hh : ∀ n : ℕ,∃ t : ℝ≥0,t≤1/(n+1:ℝ≥0) ∧ a≤X t ω := mem_iInter.mp hω
    choose t ht hx using hh
    have ht0 : Tendsto t atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ zero_le) ht
    have hx0 := (hc ω).continuousAt.tendsto.comp ht0
    exact (not_le_of_gt (h0 ω)) (ge_of_tendsto' hx0 hx)
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hm n).nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at h
  simpa only [ENNReal.toReal_zero,Function.comp_def,Measure.real,E] using
    (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞)≠∞)).comp h

end
end MindFormal.A595Carried
