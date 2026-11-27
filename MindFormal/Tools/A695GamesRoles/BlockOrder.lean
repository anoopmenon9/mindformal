import MindFormal.Tools.A695GamesRoles.BlockSolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set A617Transaction.HeldGaussian
open scoped BigOperators

theorem held_axis_half (c eta tau H : ℝ) (hc : c ≠ 0)
    (decay : Real.exp (-(eta*c^2/tau)*H) = 1/2) (v : Fin 2 → ℝ) :
    heldValueMap ![c,0] eta tau 0 H v = allocationA v := by
  rw [neg_mul] at decay
  funext i
  fin_cases i
  · norm_num [heldValueMap, allocationA, Fin.sum_univ_two]
    rw [decay]
    field_simp [hc]
    ring
  · norm_num [heldValueMap, allocationA, Fin.sum_univ_two]

theorem held_diagonal_half (c eta tau H : ℝ) (hc : c ≠ 0)
    (decay : Real.exp (-(eta*(c^2+c^2)/tau)*H) = 1/2) (v : Fin 2 → ℝ) :
    heldValueMap ![c,c] eta tau 0 H v = allocationB v := by
  rw [neg_mul] at decay
  funext i
  fin_cases i <;>
    norm_num [heldValueMap, allocationB, Fin.sum_univ_two] <;>
    rw [decay] <;> field_simp [hc] <;> ring

def exposureA (c : ℝ) : Fin 2 → ℝ := ![c,0]
def exposureB (c : ℝ) : Fin 2 → ℝ := ![c/Real.sqrt 2,c/Real.sqrt 2]

/-- The two matrices are derived from III with nonzero, equally scaled
presence directions and the same elapsed acquisition dose. -/
theorem held_exposure_maps {c eta tau : ℝ} (hc : 0 < c) (he : 0 < eta) (ht : 0 < tau) :
    let gamma := eta*c^2/tau
    let H := Real.log 2/gamma
    0 < H ∧
    (∑ i, exposureA c i ^ 2) = c^2 ∧
    (∑ i, exposureB c i ^ 2) = c^2 ∧
    (∀ v, heldValueMap (exposureA c) eta tau 0 H v = allocationA v) ∧
    (∀ v, heldValueMap (exposureB c) eta tau 0 H v = allocationB v) := by
  intro gamma H
  have hg : 0 < gamma := div_pos (mul_pos he (sq_pos_of_pos hc)) ht
  have hh := held_half_decay hg
  have hs : (c/Real.sqrt 2)^2+(c/Real.sqrt 2)^2 = c^2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  refine ⟨hh.1, ?_, ?_, ?_, ?_⟩
  · norm_num [exposureA, Fin.sum_univ_two]
  · simpa only [exposureB, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using hs
  · intro v
    exact held_axis_half c eta tau H hc.ne' hh.2 v
  · intro v
    apply held_diagonal_half (c/Real.sqrt 2) eta tau H (div_ne_zero hc.ne' (by positivity))
    rw [hs]
    exact hh.2

end
end MindFormal.A695GamesRoles
