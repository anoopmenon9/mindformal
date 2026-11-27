import MindFormal.Example.TaskPreparations.Experiments
import MindFormal.Example.TaskPreparations.Bounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The full III residual near the trained trace. All five predictors and
both value kinds remain; these are coefficient-domain estimates for the later barrier proof. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped BigOperators

def learnerKappa (b : Fin 2) : ℝ := if b = 0 then 1 else 1 / 10
def learnerEta (speed : ℝ) (b : Fin 2) : ℝ := if b = 0 then 2 * speed else speed
def learnerR0 (i : Fin 5) : ℝ := if i = 1 then 1 else 0

theorem learner_residual_error (x r v : Fin 5 → ℝ) (κ κ₀ : ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 2) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 2)
    (hnear : ∀ i, |r i - learnerR0 i| ≤ 4 * tiny) (hv : ∀ i, |v i| ≤ 2)
    (hκ : |κ - κ₀| ≤ 2 * tiny) :
    |(κ + ∑ i, (tiny * (x i - r i) - r i) * v i) - (κ₀ - v 1)| ≤ 62 * tiny := by
  have htiny := tiny_pos
  have hsum : ∑ i, learnerR0 i * v i = v 1 := by simp [learnerR0]
  have he : (κ + ∑ i, (tiny * (x i - r i) - r i) * v i) - (κ₀ - v 1) =
      (κ - κ₀) + ∑ i, (tiny * (x i - r i) - (r i - learnerR0 i)) * v i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hsum]
    ring
  have hs := sum_bound (fun i ↦ (tiny * (x i - r i) - (r i - learnerR0 i)) * v i)
    (A := 12 * tiny) (fun i ↦ by
      have hxr : |x i - r i| ≤ 2 := abs_le.mpr
        ⟨by linarith [(hx i).1, (hr i).2], by linarith [(hx i).2, (hr i).1]⟩
      have ha : |tiny * (x i - r i)| ≤ 2 * tiny := by
        rw [abs_mul, abs_of_pos tiny_pos]
        nlinarith [mul_le_mul_of_nonneg_left hxr tiny_pos.le]
      have hb := (abs_sub _ _).trans (add_le_add ha (hnear i))
      rw [abs_mul]
      have hh := mul_le_mul hb (hv i) (abs_nonneg _) (by positivity : 0 ≤ 2 * tiny + 4 * tiny)
      nlinarith)
  rw [he]
  have hh := (abs_add_le _ _).trans (add_le_add hκ hs)
  norm_num at hh
  linarith

theorem learner_full_III_error (x r v : Fin 5 → ℝ) (κ κ₀ η : ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 2) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 2)
    (hnear : ∀ i, |r i - learnerR0 i| ≤ 4 * tiny) (hv : ∀ i, |v i| ≤ 2)
    (hκ : |κ - κ₀| ≤ 2 * tiny) (hκ₀ : |κ₀| ≤ 1) (hη : |η| ≤ 2) (i : Fin 5) :
    |r i * η * (κ + ∑ j, (tiny * (x j - r j) - r j) * v j) -
      (if i = 1 then η * (κ₀ - v i) else 0)| ≤ 1000 * tiny := by
  have htiny := tiny_pos
  let δ := κ + ∑ j, (tiny * (x j - r j) - r j) * v j
  have herr := learner_residual_error x r v κ κ₀ hx hr hnear hv hκ
  have hδ : |δ| ≤ 4 := by
    have he : δ = (δ - (κ₀ - v 1)) + (κ₀ - v 1) := by ring
    have hh := (abs_add_le (δ - (κ₀ - v 1)) (κ₀ - v 1)).trans
      (add_le_add herr ((abs_sub _ _).trans (add_le_add hκ₀ (hv 1))))
    rw [← he] at hh
    have hsmall : 62 * tiny < 1 := by norm_num [tiny]
    linarith
  by_cases hi : i = 1
  · subst i
    rw [ite_eq_left rfl]
    change |r 1 * η * δ - η * (κ₀ - v 1)| ≤ _
    have he : r 1 * η * δ - η * (κ₀ - v 1) =
        η * ((r 1 - 1) * δ + (δ - (κ₀ - v 1))) := by ring
    rw [he, abs_mul]
    have hr0 : |r 1 - 1| ≤ 4 * tiny := by simpa [learnerR0] using hnear 1
    have hp : |(r 1 - 1) * δ| ≤ 16 * tiny := by
      rw [abs_mul]
      have hh := mul_le_mul hr0 hδ (abs_nonneg _) (by positivity : 0 ≤ 4 * tiny)
      nlinarith
    have hb := (abs_add_le _ _).trans (add_le_add hp herr)
    have hh := mul_le_mul hη hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [tiny_pos]
  · rw [ite_eq_right hi, sub_zero]
    change |r i * η * δ| ≤ _
    have hri : |r i| ≤ 4 * tiny := by simpa [learnerR0, hi] using hnear i
    rw [abs_mul, abs_mul]
    have ha := mul_le_mul hri hη (abs_nonneg _) (by positivity : 0 ≤ 4 * tiny)
    have hb := mul_le_mul ha hδ (abs_nonneg _) (by positivity : 0 ≤ 4 * tiny * 2)
    nlinarith [tiny_pos]

theorem learner_residual_formula (speed : ℚ) (hs : 0 < speed)
    (s : MindState (Fin 5) 2 Unit Unit) (u : Fin 5 → ℝ)
    (hr : ∀ i, 0 ≤ mindTrace s i ()) (b : Fin 2) :
    assembledResidual (mind (learnerData speed) (learner_admissible speed hs)).drift u s () b =
      (mind (learnerData speed) (learner_admissible speed hs)).drift.reward u b +
        ∑ i, (tiny * (mindActivity s i - mindTrace s i ()) - mindTrace s i ()) *
          mindValue s i b () := by
  unfold assembledResidual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold learnerData
  rw [assembledPresenceRate, Fintype.sum_unique, table_derivative _ _ _ _ _ _ _ _ _ _ _
    (fun l ↦ by cases l; exact hr i), table_presence]
  norm_num [mind, RationalMind.toInstance, EquationInstance.drift, data, tinyQ_cast]

end
end MindFormal.TaskPreparations
