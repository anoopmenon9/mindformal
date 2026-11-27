import MindFormal.Tools.A617Judgment.SupportPrimitives
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section

theorem clip_distance_to_affine {a b L : ℝ} (hb : 0 ≤ b) (hbL : b ≤ L) :
    |min |a| L-b| ≤ |a-b| := by
  have h := (abs_lipschitz.min_const L).dist_le_mul a b
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,abs_of_nonneg hb,min_eq_left hbL] using h

/-- Finite physical primary input is charged separately from the value
discrepancy. The actual value may have either sign or exceed the clip. -/
theorem drive_distance_to_affine {ε L u ub a b U ep δ : ℝ}
    (hε : 0 ≤ ε) (_hL : 0 ≤ L) (hu : 0 ≤ u) (huU : u ≤ U)
    (hex0 : 0 ≤ u - ub) (hex : u - ub ≤ ep) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hδ : 0 ≤ δ) (hd : |a - b| ≤ δ) :
    |u*(ε+min |a| L)-ub*(ε+b)| ≤ U*δ+ep*(ε+L) := by
  have hclip := (clip_distance_to_affine hb hbL).trans hd
  have hid : u*(ε+min |a| L)-ub*(ε+b)=
      u*(min |a| L-b)+(u-ub)*(ε+b) := by ring
  rw [hid]
  calc
    _ ≤ |u*(min |a| L-b)|+|(u-ub)*(ε+b)| := abs_add_le _ _
    _ = u*|min |a| L-b|+(u-ub)*(ε+b) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hex0,
        abs_of_nonneg (add_nonneg hε hb)]
    _ ≤ U*δ+ep*(ε+L) := add_le_add
      ((mul_le_mul_of_nonneg_left hclip hu).trans (mul_le_mul_of_nonneg_right huU hδ))
      (mul_le_mul hex (add_le_add le_rfl hbL) (add_nonneg hε hb)
        (hex0.trans hex))

end
end MindFormal.A617Judgment.SupportLearning
