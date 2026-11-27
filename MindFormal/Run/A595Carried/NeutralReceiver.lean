import MindFormal.Run.A595Carried.NeutralWriteBounds

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open scoped BigOperators

theorem neutral_unfed_write_bound {N : ℕ} (s : MindState (Fin N) 1 Unit Unit)
    {m β K Y : ℝ} (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hx : ∀ i, mindActivity s i ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ j, mindTrace s j () ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ K)
    (i j : Fin N) (hy : mindActivity s i ≤ Y) :
    |m*((1-β)*mindTrace s j ()*(-∑ l,mindRelation s i l*mindActivity s l)+
      β*mindActivity s i*(mindTrace s j ()-mindRelation s i j))| ≤
      m*(N*K+Y*(1+K)) := by
  have hp := neutral_prediction_bound s hK (by norm_num : (0:ℝ)≤1)
    (fun l ↦ by rw [abs_of_nonneg (hx l).1]; exact (hx l).2) hw i
  simp only [mul_one] at hp
  have hc : |mindTrace s j ()-mindRelation s i j| ≤ 1+K := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (hr j).1]
    linarith [(hr j).2,hw i j]
  have ha : |(1-β)*mindTrace s j ()*(-∑ l,mindRelation s i l*mindActivity s l)| ≤ N*K := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hβ1),abs_of_nonneg (hr j).1]
    have h01 : (1-β)*mindTrace s j () ≤ 1 := by
      nlinarith [(hr j).1,(hr j).2]
    have hnn := mul_nonneg (sub_nonneg.mpr hβ1) (hr j).1
    exact (mul_le_mul_of_nonneg_left hp hnn).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h01
        (show 0 ≤ (N:ℝ)*K by positivity))
  have hb : |β*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| ≤ Y*(1+K) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hβ,abs_of_nonneg (hx i).1]
    have h0 : β*mindActivity s i ≤ Y := by nlinarith [(hx i).1]
    exact mul_le_mul h0 hc (abs_nonneg _) hY
  rw [abs_mul,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha hb)) hm

end
end MindFormal.A595Carried
