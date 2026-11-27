import MindFormal.Tools.A617Judgment.EpisodeAveragedCoordinates
set_option linter.style.header false

/-! The averaged row depends on learning speed and training time through
their dose. Slowing learning at fixed dose preserves the comparison. -/
namespace MindFormal.A617Judgment
noncomputable section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem matrixLearningCoordinates_dose (M : Matrix I I ℝ) (hM : IsUnit M)
    (m : ℝ) (f : I → ℝ) (T : ℝ) :
    matrixLearningCoordinates M m f T = matrixLearningCoordinates M 1 f (m*T) := by
  unfold matrixLearningCoordinates
  rw [matrixLearningRow_closed M hM,matrixLearningRow_closed M hM]
  have he : -m*T = -1*(m*T) := by ring
  rw [he]

end
end MindFormal.A617Judgment
