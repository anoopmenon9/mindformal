import MindFormal.Tools.A641Practice.QueryDerivative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set

theorem query_turning_branch {L z g θ : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hg : 0 ≤ g) (hθ : θ < 1) (hbase : g*L < (1-θ)*z) :
    0 < (1-θ)*z-g*(L+queryTurning L z g θ*z) := by
  have hC : 0 < (1-θ)*z := mul_pos (by linarith) hz
  have hD : 0 < (1-θ)*z+g*L := add_pos_of_pos_of_nonneg hC (mul_nonneg hg hL.le)
  have he : (1-θ)*z-g*(L+queryTurning L z g θ*z)=
      ((1-θ)*z)*((1-θ)*z-g*L)/((1-θ)*z+g*L) := by
    dsimp only [queryTurning]
    field_simp [hz.ne',hD.ne']
    ring
  rw [he]
  exact div_pos (mul_pos hC (sub_pos.mpr hbase)) hD

theorem query_requirement_before {L z g θ x y : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hg : 0 ≤ g) (hθ0 : 0 < θ) (hθ : θ < 1) (hx : 0 < x) (hxy : x < y)
    (hbranch : 0 < (1-θ)*z-g*(L+y*z)) (hturn : y ≤ queryTurning L z g θ) :
    queryRequirement L z g θ y < queryRequirement L z g θ x := by
  have hb j (hj : j ∈ Icc x y) : 0 < (1-θ)*z-g*(L+j*z) := by
    have hp := mul_nonneg (mul_nonneg hg hz.le) (sub_nonneg.mpr hj.2)
    nlinarith
  have hd j (hj : j ∈ Icc x y) :=
    query_requirement_derivative hθ (hx.trans_le hj.1) (hb j hj)
  have hm : StrictAntiOn (queryRequirement L z g θ) (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
      (fun j hj ↦ (hd j hj).continuousAt.continuousWithinAt)
    intro j hj
    have hjcc := interior_subset hj
    have hjy : j < y := (show j ∈ Ioo x y by simpa only [interior_Icc] using hj).2
    rw [(hd j hjcc).deriv]
    exact (query_derivative_sign hL hz hg hθ0 hθ (hx.trans_le hjcc.1) (hb j hjcc)).1.mpr
      (hjy.trans_le hturn)
  exact hm ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

theorem query_requirement_after {L z g θ x y : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hg : 0 ≤ g) (hθ0 : 0 < θ) (hθ : θ < 1) (hx : 0 < x) (hxy : x < y)
    (hbranch : 0 < (1-θ)*z-g*(L+y*z)) (hturn : queryTurning L z g θ ≤ x) :
    queryRequirement L z g θ x < queryRequirement L z g θ y := by
  have hb j (hj : j ∈ Icc x y) : 0 < (1-θ)*z-g*(L+j*z) := by
    have hp := mul_nonneg (mul_nonneg hg hz.le) (sub_nonneg.mpr hj.2)
    nlinarith
  have hd j (hj : j ∈ Icc x y) :=
    query_requirement_derivative hθ (hx.trans_le hj.1) (hb j hj)
  have hm : StrictMonoOn (queryRequirement L z g θ) (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y)
      (fun j hj ↦ (hd j hj).continuousAt.continuousWithinAt)
    intro j hj
    have hjcc := interior_subset hj
    have hxj : x < j := (show j ∈ Ioo x y by simpa only [interior_Icc] using hj).1
    rw [(hd j hjcc).deriv]
    exact (query_derivative_sign hL hz hg hθ0 hθ (hx.trans_le hjcc.1) (hb j hjcc)).2.2.mpr
      (hturn.trans_lt hxj)
  exact hm ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

end
end MindFormal.A641Practice
