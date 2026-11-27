import MindFormal.Equations.AssembledDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open scoped BigOperators

theorem neutral_prediction_bound {N : ℕ} (s : MindState (Fin N) 1 Unit Unit)
    {K X : ℝ} (hK : 0 ≤ K) (_hX : 0 ≤ X)
    (hx : ∀ j, |mindActivity s j| ≤ X)
    (hw : ∀ i j, |mindRelation s i j| ≤ K) (i : Fin N) :
    |∑ l,mindRelation s i l*mindActivity s l| ≤ N*K*X := by
  calc
    _ ≤ ∑ l,|mindRelation s i l*mindActivity s l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N,K*X := Finset.sum_le_sum fun l _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hw i l) (hx l) (abs_nonneg _) hK
    _ = _ := by simp; ring

theorem neutral_write_bound {N : ℕ} (s : MindState (Fin N) 1 Unit Unit)
    (u : Fin N → ℝ) {m β K : ℝ} (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ K) (i j : Fin N) :
    |m*((1-β)*mindTrace s j ()*(u i-∑ l,mindRelation s i l*mindActivity s l)+
      β*mindActivity s i*(mindTrace s j ()-mindRelation s i j))| ≤
      m*(1+(N+1)*K) := by
  have hp := neutral_prediction_bound s hK (by norm_num : (0:ℝ) ≤ 1)
    (fun l ↦ by rw [abs_of_nonneg (hx l).1]; exact (hx l).2) hw i
  simp only [mul_one] at hp
  have he : |u i-∑ l,mindRelation s i l*mindActivity s l| ≤ 1+N*K :=
    (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (hu i).1]; exact (hu i).2) hp)
  have hb : |mindTrace s j ()-mindRelation s i j| ≤ 1+K :=
    (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (hr j).1]; exact (hr j).2) (hw i j))
  have hw1 : |(1-β)*mindTrace s j ()*
      (u i-∑ l,mindRelation s i l*mindActivity s l)| ≤ (1-β)*(1+N*K) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by linarith) (hr j).1)]
    apply (mul_le_mul_of_nonneg_left he (mul_nonneg (by linarith) (hr j).1)).trans
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-β) (sub_nonneg.mpr (hr j).2),
      mul_nonneg (by positivity : 0 ≤ 1+N*K)
        (mul_nonneg (by linarith : 0 ≤ 1-β) (sub_nonneg.mpr (hr j).2))]
  have hw2 : |β*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| ≤ β*(1+K) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hβ (hx i).1)]
    apply (mul_le_mul_of_nonneg_left hb (mul_nonneg hβ (hx i).1)).trans
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr (hx i).2),
      mul_nonneg (by positivity : 0 ≤ 1+K)
        (mul_nonneg hβ (sub_nonneg.mpr (hx i).2))]
  rw [abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  have hh := (abs_add_le ((1-β)*mindTrace s j ()*
      (u i-∑ l,mindRelation s i l*mindActivity s l))
    (β*mindActivity s i*(mindTrace s j ()-mindRelation s i j))).trans (add_le_add hw1 hw2)
  apply hh.trans
  nlinarith [mul_nonneg (Nat.cast_nonneg N) hK,
    mul_nonneg hβ (mul_nonneg (Nat.cast_nonneg N) hK),
    mul_nonneg (by linarith : 0 ≤ 1-β) hK]

end
end MindFormal.A595Carried
