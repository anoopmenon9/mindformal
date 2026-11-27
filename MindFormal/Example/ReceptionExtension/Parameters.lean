import MindFormal.Example.ReceptionExtension.Bounds
import MindFormal.Example.ReceptionExtension.Arithmetic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open scoped NNReal

/-- RV1.7–9 have finite strictly positive witnesses at every positive
failure allowance. The complete-field constants are the proved constants,
and the Brownian amplitude remains strictly positive. -/
theorem positive_parameters (δ : ℝ) (hδ : 0 < δ) :
    ∃ h r e ε : ℝ, 0 < h ∧ 0 < r ∧ r < 1/24 ∧ 0 < e ∧ 0 < ε ∧
      h < r/(4*commonB) ∧ h < margin/(24*commonL*commonB) ∧
      e*Real.exp (2*commonL*h) < r/4 ∧
      e*Real.exp (2*commonL*h) < margin*h/24 ∧
      min 1 (20*ε^2*h/e^2) < δ := by
  have hb : 0 < commonB := lt_of_lt_of_le (by norm_num) common_bounds.2.1
  have hL : 0 < (commonL:ℝ) := lt_of_lt_of_le (by norm_num) common_bounds.1
  have hm := margin_positive
  let r : ℝ := 1/100
  have hr : 0 < r := by norm_num [r]
  let k := min (r/(4*commonB)) (margin/(24*commonL*commonB))
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  let h := k/2
  have hh : 0 < h := by positivity
  have hsmall : h < r/(4*commonB) :=
    (show h < k by dsimp [h]; linarith).trans_le (min_le_left _ _)
  have hgap : h < margin/(24*commonL*commonB) :=
    (show h < k by dsimp [h]; linarith).trans_le (min_le_right _ _)
  let d := min (r/4) (margin*h/24)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  let e := d/(2*Real.exp (2*commonL*h))
  have he : 0 < e := by positivity
  have heq : e*Real.exp (2*commonL*h)=d/2 := by
    dsimp [e]
    field_simp
  have hclose : e*Real.exp (2*commonL*h) < r/4 := by
    rw [heq]
    exact (show d/2 < d by linarith).trans_le (min_le_left _ _)
  have hnoise : e*Real.exp (2*commonL*h) < margin*h/24 := by
    rw [heq]
    exact (show d/2 < d by linarith).trans_le (min_le_right _ _)
  let ε := Real.sqrt (δ*e^2/(40*h))
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hsq : ε^2=δ*e^2/(40*h) := Real.sq_sqrt (by positivity)
  have hbill : 20*ε^2*h/e^2=δ/2 := by
    rw [hsq]
    field_simp [ne_of_gt hh,ne_of_gt he]
    ring
  refine ⟨h,r,e,ε,hh,hr,by norm_num [r],he,hε,hsmall,hgap,hclose,hnoise,?_⟩
  rw [hbill]
  exact (min_le_right _ _).trans_lt (by linarith)

end
end MindFormal.ReceptionExtension
