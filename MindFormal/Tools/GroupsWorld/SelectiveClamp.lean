import MindFormal.Tools.GroupsWorld.ProjectedCutoff
set_option linter.style.header false

/-! Cap exactly a specified subsystem, preserving signed learned coordinates. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set
open scoped NNReal Topology

variable {I K : Type*}

open Classical in
def selectiveClamp (e : K → I) (R : ℝ≥0) (x : I → ℝ) : I → ℝ :=
  fun i ↦ if i ∈ range e then clampBox R x i else x i

theorem stateSelect_selectiveClamp (e : K → I) (R : ℝ≥0) (x : I → ℝ) :
    stateSelect e (selectiveClamp e R x) = clampBox R (stateSelect e x) := by
  classical
  funext k
  simp only [stateSelect_apply, selectiveClamp, mem_range_self, ite_true]
  rfl

theorem selectiveClamp_zero (e : K → I) (R : ℝ≥0) : selectiveClamp e R (0 : I → ℝ) = 0 := by
  classical
  funext i
  simp only [selectiveClamp, clampBox, Pi.zero_apply]
  split_ifs <;> simp

variable [Fintype I] [Fintype K]

omit [Fintype K] in
theorem selectiveClamp_lipschitz (e : K → I) (R : ℝ≥0) :
    LipschitzWith 1 (selectiveClamp e R) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  by_cases hi : i ∈ range e
  · simp only [Pi.sub_apply, selectiveClamp, ite_eq_left hi]
    exact (norm_le_pi_norm (clampBox R x - clampBox R y) i).trans
      (by simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        (clampBox_lipschitz (I := I) R).dist_le_mul x y)
  · simpa only [Pi.sub_apply, selectiveClamp, ite_eq_right hi] using norm_le_pi_norm (x - y) i

omit [Fintype K] in
theorem selectiveClamp_norm_le (e : K → I) (R : ℝ≥0) (x : I → ℝ) :
    ‖selectiveClamp e R x‖ ≤ ‖x‖ := by
  have h := (selectiveClamp_lipschitz e R).dist_le_mul x 0
  simpa only [selectiveClamp_zero, dist_zero_right, NNReal.coe_one, one_mul] using h

omit [Fintype I] in
theorem stateSelect_selectiveClamp_norm_le (e : K → I) (R : ℝ≥0) (x : I → ℝ) :
    ‖stateSelect e (selectiveClamp e R x)‖ ≤ ‖stateSelect e x‖ := by
  rw [stateSelect_selectiveClamp]
  exact norm_clampBox_le R (stateSelect e x)

omit [Fintype I] in
theorem stateSelect_selectiveClamp_le (e : K → I) (R : ℝ≥0) (x : I → ℝ) :
    ‖stateSelect e (selectiveClamp e R x)‖ ≤ R := by
  rw [stateSelect_selectiveClamp]
  exact mem_closedBall_zero_iff.mp (clampBox_mem R (stateSelect e x))

omit [Fintype I] in
theorem selectiveClamp_eq_of_norm_le (e : K → I) {R : ℝ≥0} {x : I → ℝ}
    (hx : ‖stateSelect e x‖ ≤ R) : selectiveClamp e R x = x := by
  classical
  have hcl := clampBox_of_mem (mem_closedBall_zero_iff.mpr hx)
  funext i
  by_cases hi : i ∈ range e
  · obtain ⟨k, rfl⟩ := hi
    simp only [selectiveClamp, mem_range_self, ite_true]
    exact congrFun hcl k
  · simp only [selectiveClamp, ite_eq_right hi]

end
end MindFormal.GroupsWorld
