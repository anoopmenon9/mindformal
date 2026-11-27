import MindFormal.Run.A595Carried.NeutralTargets

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open A595Carried
open scoped BigOperators

/-- Both structural writers on an arbitrary activity/trace box. The box
is used in an estimate; it is not a cap in the physical equations. -/
theorem neutral_write_bound_general {N : ℕ} (z : MindState (Fin N) 1 Unit Unit)
    (u : Fin N → ℝ) {m β K X R U : ℝ}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hR : 0 ≤ R)
    (hu : ∀ i, |u i| ≤ U) (hx : ∀ i, |mindActivity z i| ≤ X)
    (hr : ∀ i, |mindTrace z i ()| ≤ R)
    (hw : ∀ i j, |mindRelation z i j| ≤ K) (i j : Fin N) :
    |m*((1-β)*mindTrace z j ()*(u i-∑ l,mindRelation z i l*mindActivity z l)+
      β*mindActivity z i*(mindTrace z j ()-mindRelation z i j))| ≤
      m*(R*(U+N*K*X)+X*(R+K)) := by
  have hp := neutral_prediction_bound z hK hX hx hw i
  have he := (abs_sub (u i) (∑ l,mindRelation z i l*mindActivity z l)).trans
    (add_le_add (hu i) hp)
  have hb := (abs_sub (mindTrace z j ()) (mindRelation z i j)).trans
    (add_le_add (hr j) (hw i j))
  have hc1 : |(1-β)*mindTrace z j ()| ≤ R := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-β by linarith)]
    exact (mul_le_mul_of_nonneg_left (hr j) (by linarith)).trans
      (by nlinarith)
  have hc2 : |β*mindActivity z i| ≤ X := by
    rw [abs_mul,abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left (hx i) hβ).trans (by nlinarith)
  rw [abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  apply (abs_add_le _ _).trans
  simp only [abs_mul] at hc1 hc2 ⊢
  exact add_le_add (mul_le_mul hc1 he (abs_nonneg _) hR)
    (mul_le_mul hc2 hb (abs_nonneg _) hX)

theorem neutral_target_perturb_general {N : ℕ} (u : Fin N → ℝ)
    (z : MindState (Fin N) 1 Unit Unit) {K X g : ℝ}
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hg : 0 ≤ g)
    (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, |mindActivity z i| ≤ X)
    (hw : ∀ i j, |mindRelation z i j| ≤ K) (i : Fin N) :
    |normalizedTarget 1 g (neutralInputs u z) i-normalizedTarget 1 0 u i| ≤
      N^2*K*X+g := by
  have hp (j : Fin N) : |neutralInputs u z j-u j| ≤ N*K*X := by
    have hh := abs_max_sub_max_le_abs
      (u j+∑ l,mindRelation z j l*mindActivity z l) (u j) 0
    rw [max_eq_left (hu j)] at hh
    simp only [add_sub_cancel_left] at hh
    exact hh.trans (neutral_prediction_bound z hK hX hx hw j)
  have hh := normalizedTarget_lipschitz (g := g) (by norm_num : (0 : ℝ) < 1)
    (neutralInputs u z) u (neutral_inputs_nonnegative u z) hu i
  norm_num only [one_div,inv_one,one_mul] at hh
  have hs : (∑ j,|neutralInputs u z j-u j|) ≤ N^2*K*X := by
    calc
      _ ≤ ∑ _j : Fin N,N*K*X := Finset.sum_le_sum fun j _ ↦ hp j
      _ = _ := by simp; ring
  have ht : |normalizedTarget 1 g u i-normalizedTarget 1 0 u i| ≤ g := by
    have h := abs_max_sub_max_le_abs (u i/pool 1 u-g) (u i/pool 1 u) 0
    simpa only [normalizedTarget,sub_zero,sub_sub_cancel_left,abs_neg,abs_of_nonneg hg] using h
  exact (abs_sub_le _ (normalizedTarget 1 g u i) _).trans
    (add_le_add (hh.trans hs) ht)

end
end MindFormal.A695LearningValue
