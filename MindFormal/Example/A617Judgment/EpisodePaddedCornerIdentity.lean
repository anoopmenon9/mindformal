import MindFormal.Example.A617Judgment.EpisodeTuning
import MindFormal.Tools.A617Judgment.EpisodeCornerError
set_option linter.style.header false

/-! The vanishing population-error calculation is exactly the one in
the finite native certificate, with bx=t and U=nu=1/t. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Episodes
variable {N : ℕ} (M : ℕ)

theorem finiteCorner_activityError_count (P : Parameters) (t Kw X : ℝ)
    (ht : 0 < t) (ht1 : t < 1) :
    activityError (finiteCorner P t ht ht1) t⁻¹ Kw X t M =
      cornerActivityError M P.activity.σ Kw X t := by
  have ht' := ne_of_gt ht
  have he : P.activity.σ+t⁻¹-(M : ℝ)*Kw*X =
      (1+(P.activity.σ-(M : ℝ)*Kw*X)*t)/t := by
    field_simp
    ring
  dsimp only [activityError,finiteCorner,cornerActivityError]
  rw [he,div_div_eq_mul_div]

theorem finiteCorner_populationError_count (P : Parameters) (Q : Generator (Fin N))
    (d : Fin N → ℝ) (t dose Kw X : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    Real.exp (dose*matrixBound (finiteCorner P t ht ht1) X M)*dose*
      (forceError (finiteCorner P t ht ht1) t⁻¹ X
        (activityError (finiteCorner P t ht ht1) t⁻¹ Kw X t M)+
       matrixError (finiteCorner P t ht ht1) t⁻¹ X
        (activityError (finiteCorner P t ht ht1) t⁻¹ Kw X t M) M*
          learnedCeiling (finiteCorner P t ht ht1) Q d t⁻¹) =
      cornerPopulationError Q d M P.rate P.activity.σ P.activity.g dose Kw X t := by
  rw [finiteCorner_activityError_count M,finiteCorner_ceiling]
  dsimp only [cornerPopulationError,cornerForceError,cornerMatrixError,
    cornerMatrixBound,forceError,matrixError,matrixBound]
  rw [finiteCorner_amplitude]
  simp only [finiteCorner,sub_sub_cancel]
  have he : t^2*t⁻¹ = t := by field_simp
  rw [he]

end
end MindFormal.A617Judgment.EpisodeFamily
