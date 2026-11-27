import MindFormal.Tools.A617Judgment.EpisodeAveragedCoordinates
import MindFormal.Tools.A617Judgment.AccretiveAccuracy
set_option linter.style.header false

/-! A coordinatewise finite-dose bill against any independently
calculated comparison bank, retaining its complete forcing residual. -/
namespace MindFormal.A617Judgment
noncomputable section
open Matrix
open scoped BigOperators RealInnerProductSpace
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem matrixLearningCoordinates_comparison (M : Matrix I I ℝ) {c m : ℝ}
    (hc : 0 < c) (hm : 0 ≤ m)
    (hM : ∀ v : I → ℝ, c*(∑ j, v j^2) ≤ v ⬝ᵥ (M *ᵥ v))
    (f w : I → ℝ) {T : ℝ} (hT : 0 ≤ T) (j : I) :
    |matrixLearningCoordinates M m f T j-w j| ≤
      ‖WithLp.toLp 2 (f-M *ᵥ w)‖/c+Real.exp (-c*(m*T))*‖WithLp.toLp 2 w‖ := by
  have hr : WithLp.toLp 2 f-matrixOperator M (WithLp.toLp 2 w) =
      WithLp.toLp 2 (f-M *ᵥ w) := by
    apply WithLp.ofLp_injective
    rfl
  have hh := learningRow_comparison (matrixOperator M) hc hm
    (matrixOperator_coercive M c hM) (WithLp.toLp 2 f) (WithLp.toLp 2 w) hT
  rw [hr] at hh
  apply le_trans ?_ hh
  simpa only [matrixLearningCoordinates,matrixLearningRow,Real.norm_eq_abs,
    PiLp.sub_apply,WithLp.ofLp_toLp] using
      PiLp.norm_apply_le (matrixLearningRow M m f T-WithLp.toLp 2 w) j

end
end MindFormal.A617Judgment
