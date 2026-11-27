import MindFormal.Tools.A617Settling.ConeDrift
import MindFormal.Tools.Saturation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The same cone forces a strict increase of each of the two native
scores. No boundedness of the entering value coordinates is imposed. -/
namespace MindFormal.A617Settling
noncomputable section
open Set

def score (attention : Bool) (x v w : ℝ) : ℝ :=
  x + (Real.tanh v + if attention then Real.tanh w else -Real.tanh w) / 10

theorem score_increases_of_cone (c : Bool)
    {x₀ x₁ v₀ v₁ w₀ w₁ ε K d bx bv bw : ℝ} (hε : 0 ≤ ε)
    (hx : ε * bx - K * d ≤ x₁ - x₀)
    (hv : |v₁ - v₀ - ε * bv| ≤ K * d)
    (hw : |w₁ - w₀ - ε * bw| ≤ K * d)
    (hc : (6 / 5 : ℝ) * K * d < ε * (bx - (1 / 10 : ℝ) * (|bv| + |bw|))) :
    score c x₀ v₀ w₀ < score c x₁ v₁ w₁ := by
  have hvl : |v₁ - v₀| ≤ ε * |bv| + K * d := by
    have htri := abs_add_le (v₁ - v₀ - ε * bv) (ε * bv)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hε] at htri
    linarith only [htri, hv]
  have hwl : |w₁ - w₀| ≤ ε * |bw| + K * d := by
    have htri := abs_add_le (w₁ - w₀ - ε * bw) (ε * bw)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hε] at htri
    linarith only [htri, hw]
  have htv : |Real.tanh v₁ - Real.tanh v₀| ≤ ε * |bv| + K * d := by
    have h := Saturation.tanh_lipschitz.norm_sub_le v₁ v₀
    simp only [Real.norm_eq_abs, NNReal.coe_one, one_mul] at h
    exact h.trans hvl
  have htw : |Real.tanh w₁ - Real.tanh w₀| ≤ ε * |bw| + K * d := by
    have h := Saturation.tanh_lipschitz.norm_sub_le w₁ w₀
    simp only [Real.norm_eq_abs, NNReal.coe_one, one_mul] at h
    exact h.trans hwl
  have htv' := (abs_le.mp htv).1
  have htw' := abs_le.mp htw
  cases c <;> simp only [score, Bool.false_eq_true, ite_false, ite_true] <;>
    nlinarith only [hx, htv', htw'.1, htw'.2, hc]

end
end MindFormal.A617Settling
