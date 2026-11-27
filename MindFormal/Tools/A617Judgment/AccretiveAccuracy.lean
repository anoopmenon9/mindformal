import MindFormal.Tools.A617Judgment.AccretiveIntegral
set_option linter.style.header false

/-! A finite-dose bound against a separately computed comparison row.
The full forcing residual is charged; no equilibrium is assumed. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory NormedSpace
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem learningRow_sub (A : E →L[ℝ] E) (m : ℝ) (v w : E) (t : ℝ) :
    learningRow A m (v-w) t = learningRow A m v t-learningRow A m w t := by
  have he (s : ℝ) : learningVelocity A m (v-w) s =
      learningVelocity A m v s-learningVelocity A m w s := by
    simp only [learningVelocity,decay,map_sub,smul_sub]
  unfold learningRow
  simp_rw [he]
  exact intervalIntegral.integral_sub
    ((learningVelocity_continuous A m v).intervalIntegrable 0 t)
    ((learningVelocity_continuous A m w).intervalIntegrable 0 t)

theorem learningRow_comparison (A : E →L[ℝ] E) {c m : ℝ} (hc : 0 < c)
    (hm : 0 ≤ m) (hA : ∀ v : E, c*‖v‖^2 ≤ ⟪v,A v⟫)
    (f w : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖learningRow A m f t-w‖ ≤ ‖f-A w‖/c+Real.exp (-c*(m*t))*‖w‖ := by
  have he := learningRow_sub A m f (A w) t
  rw [learningRow_on_range] at he
  have hid : learningRow A m f t-w = learningRow A m (f-A w) t-decay A (m*t) w := by
    rw [he]
    abel
  rw [hid]
  exact (norm_sub_le _ _).trans (add_le_add
    (learningRow_bound A hc hm hA (f-A w) ht)
    (decay_contract A c hA w (mul_nonneg hm ht)))

end
end MindFormal.A617Judgment
