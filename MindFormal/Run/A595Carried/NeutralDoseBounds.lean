import MindFormal.Run.A595Carried.NeutralWriteBounds

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open scoped BigOperators

theorem neutral_loss_bound {N : ℕ} (s : MindState (Fin N) 1 Unit Unit)
    {m β K : ℝ} (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hK : 0 ≤ K)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ K) (i j : Fin N) :
    |m*((1-β)*mindTrace s j ()*(∑ l,mindRelation s i l*mindActivity s l)+
      β*mindActivity s i*mindRelation s i j)| ≤ m*(N+1)*K := by
  have hp := neutral_prediction_bound s hK (by norm_num : (0:ℝ) ≤ 1)
    (fun l ↦ by rw [abs_of_nonneg (hx l).1]; exact (hx l).2) hw i
  simp only [mul_one] at hp
  have ha : |(1-β)*mindTrace s j ()*(∑ l,mindRelation s i l*mindActivity s l)| ≤ N*K := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by linarith) (hr j).1)]
    have hcoef : (1-β)*mindTrace s j () ≤ 1 := by nlinarith [(hr j).2]
    exact (mul_le_mul_of_nonneg_left hp
      (mul_nonneg (by linarith) (hr j).1)).trans (by
        nlinarith [mul_nonneg (Nat.cast_nonneg N) hK])
  have hb : |β*mindActivity s i*mindRelation s i j| ≤ K := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hβ (hx i).1)]
    have hcoef : β*mindActivity s i ≤ 1 := by nlinarith [(hx i).2]
    exact (mul_le_mul_of_nonneg_left (hw i j) (mul_nonneg hβ (hx i).1)).trans (by
      nlinarith)
  rw [abs_mul,abs_of_nonneg hm]
  have hh := (abs_add_le ((1-β)*mindTrace s j ()*
    (∑ l,mindRelation s i l*mindActivity s l))
    (β*mindActivity s i*mindRelation s i j)).trans (add_le_add ha hb)
  have h := mul_le_mul_of_nonneg_left hh hm
  nlinarith

end
end MindFormal.A595Carried
