import MindFormal.Example.Coholding.CH1.Expressions
import MindFormal.Example.Coholding.CH1.Affine
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The finite arithmetic checks cover every coordinate in both CH1
conditions. The original positive parts and absolute values occur inside
the checked complete drift. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set
open QuadraticJet

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
-- Both arms and all twenty-one full-drift coordinates are reduced in the kernel.
theorem defect_enclosure_check : ∀ joint c,
    (compute (defectE joint c)).ok = true ∧ (compute (defectE joint c)).k ≤ 10^25 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
-- All quadratic coordinates are checked on the common scaled-time box.
theorem approximate_enclosure_check : ∀ joint c,
    ((approximateE joint c).bound box).ok = true ∧
      ((approximateE joint c).bound box).mag ≤ 1/5 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
-- Normalizing both leading coefficients proves exact cancellation in all coordinates.
theorem defect_leading_check : ∀ joint c,
    (Affine.compute (compute (defectE joint c)).a).ok = true ∧
    (Affine.compute (compute (defectE joint c)).a).a = 0 ∧
    (Affine.compute (compute (defectE joint c)).a).b = 0 ∧
    (Affine.compute (compute (defectE joint c)).b).ok = true ∧
    (Affine.compute (compute (defectE joint c)).b).a = 0 ∧
    (Affine.compute (compute (defectE joint c)).b).b = 0 := by
  decide +kernel

theorem scaled_in_box {ε s : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1/1000000))
    (hs : s ∈ Set.Icc (0 : ℝ) 40) : RExpr.InBox box ![ε,s] := by
  intro i
  fin_cases i <;> norm_num [box,cap]
  · exact hε
  · exact hs

theorem defect_bound (joint : Bool) {ε s : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) (1/1000000)) (hs : s ∈ Set.Icc (0 : ℝ) 40) (c : Coord) :
    |(defectE joint c).eval ![ε,s]| ≤ (10:ℝ)^25*ε^2 := by
  have hc := defect_enclosure_check joint c
  have hz := defect_leading_check joint c
  have ha := Affine.sound (compute (defectE joint c)).a hz.1 ![ε,s]
  have hb := Affine.sound (compute (defectE joint c)).b hz.2.2.2.1 ![ε,s]
  rw [hz.2.1,hz.2.2.1] at ha
  rw [hz.2.2.2.2.1,hz.2.2.2.2.2] at hb
  norm_num at ha hb
  have hh := (sound (defectE joint c) hc.1 ![ε,s] (scaled_in_box hε hs)).2
  simp only [ha,hb,sub_zero,mul_zero,Matrix.cons_val_zero] at hh
  have hk : ((compute (defectE joint c)).k:ℝ) ≤ (10:ℝ)^25 := by exact_mod_cast hc.2
  exact hh.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg ε))

end
end MindFormal.CoholdingCH1
