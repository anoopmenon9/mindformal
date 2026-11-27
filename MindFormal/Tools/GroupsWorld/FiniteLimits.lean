import StochasticCalculus.TendstoInMeasureAlgebra
set_option linter.style.header false

/-! Finite sums of convergence-in-measure limits, without adding
measurability or independence hypotheses. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

theorem tendstoInMeasure_finsetSum_real {Ω K N : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter N} (S : Finset K)
    {f : K → N → Ω → ℝ} {g : K → Ω → ℝ}
    (h : ∀ k ∈ S, TendstoInMeasure μ (f k) l (g k)) :
    TendstoInMeasure μ (fun n ω ↦ ∑ k ∈ S, f k n ω) l (fun ω ↦ ∑ k ∈ S, g k ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    simpa only [Finset.sum_empty, edist_self, not_le.mpr hε, Set.ofPred_false, measure_empty]
      using (tendsto_const_nhds : Tendsto (fun _ : N ↦ (0 : ℝ≥0∞)) l (𝓝 0))
  | @insert k S hk ih =>
    simpa only [Finset.sum_insert hk] using
      (h k (Finset.mem_insert_self k S)).add_real_noMeas
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end
end MindFormal.GroupsWorld
