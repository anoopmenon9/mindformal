import MindFormal.Tools.ReceiptTiming.StableScalar
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.Compact

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set Filter
open scoped Topology

/-- A continuous trajectory with a finite limit is uniformly bounded on
the whole positive half-line. The bound is selected before any block length. -/
theorem convergent_halfLine_bound (v : ℝ → ℝ) (hv : Continuous v) (J : ℝ)
    (hlim : Tendsto v atTop (𝓝 J)) :
    ∃ B : ℝ,1≤B ∧ ∀ t : ℝ,0≤t → |v t|≤B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) 1 zero_lt_one)
  let A := max T 0
  have hA : 0≤A := le_max_right _ _
  let p : C(Icc (0:ℝ) A,ℝ) := ⟨fun t ↦ v t,hv.comp continuous_subtype_val⟩
  let B := max 1 (max ‖p‖ (|J|+1))
  refine ⟨B,le_max_left _ _,fun t ht ↦ ?_⟩
  by_cases hta : t≤A
  · exact (show |v t|≤‖p‖ from p.norm_coe_le_norm ⟨t,ht,hta⟩).trans
      ((le_max_left ‖p‖ (|J|+1)).trans (le_max_right _ _))
  · have htail := hT t ((le_max_left T 0).trans (le_of_not_ge hta))
    rw [Real.dist_eq] at htail
    have hab := abs_add_le (v t-J) J
    have hh : |v t| < |J|+1 := by
      rw [sub_add_cancel] at hab
      linarith
    exact hh.le.trans ((le_max_right ‖p‖ (|J|+1)).trans (le_max_right _ _))

end
end MindFormal.ReceiptTiming
