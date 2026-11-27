import MindFormal.Tools.GroupsWorld.PredictableEnergy
import Mathlib.Analysis.Normed.Lp.PiLp
set_option linter.style.header false

/-! Instantaneous original-source loadings carry the full Hilbert–Schmidt
norm. No bound on individual coordinates replaces this norm. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

abbrev HilbertRow (J : Type*) := lp (fun _ : J ↦ ℝ) 2

abbrev HilbertLoading (I J : Type*) := PiLp 2 (fun _ : I ↦ HilbertRow J)

variable {I J : Type*}

theorem hilbertRow_summable (a : HilbertRow J) : Summable fun j ↦ ‖a j‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    @Memℓp.summable J (fun _ : J ↦ ℝ) 2 (fun _ ↦ inferInstance) (by norm_num)
      a.val a.property

theorem hilbertRow_norm_sq (a : HilbertRow J) : ‖a‖ ^ 2 = ∑' j, ‖a j‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    @lp.norm_rpow_eq_tsum J (fun _ : J ↦ ℝ) 2 (fun _ ↦ inferInstance) (by norm_num) a

theorem hilbertRow_enorm_sq (a : HilbertRow J) : ‖a‖ₑ ^ 2 = ∑' j, ‖a j‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hilbertRow_norm_sq,
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg _) (hilbertRow_summable a)]
  exact tsum_congr fun j ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem hilbertLoading_norm_sq [Fintype I] (a : HilbertLoading I J) :
    ‖a‖ ^ 2 = ∑ i, ∑' j, ‖a i j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ hilbertRow_norm_sq (a i)

theorem hilbertLoading_enorm_sq [Fintype I] (a : HilbertLoading I J) :
    ‖a‖ₑ ^ 2 = ∑ i, ∑' j, ‖a i j‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hilbertRow_enorm_sq]

theorem hilbertLoading_coordinate_continuous (i : I) (j : J) :
    Continuous fun a : HilbertLoading I J ↦ a i j :=
  (lp.evalCLM ℝ (fun _ : J ↦ ℝ) 2 j).continuous.comp (PiLp.continuous_apply 2 _ i)

theorem hilbertLoading_row_enorm_sq_le [Fintype I] (a : HilbertLoading I J) (i : I) :
    (∑' j, ‖a i j‖ₑ ^ 2) ≤ ‖a‖ₑ ^ 2 := by
  rw [← hilbertRow_enorm_sq]
  exact pow_le_pow_left₀ bot_le (PiLp.enorm_apply_le a i) 2

end
end MindFormal.GroupsWorld
