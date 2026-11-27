import MindFormal.Chapters.Ch07Concepts.RowSolutions
import MindFormal.Run.CoholdingCertificate.RowEstimate
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ}

def activityVector (a : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 a
def activitySpan (a : Fin N → ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  ℝ ∙ activityVector a

theorem activityVector_norm_sq (a : Fin N → ℝ) :
    ‖activityVector a‖ ^ 2 = ∑ j, a j ^ 2 := by
  simpa only [activityVector] using EuclideanSpace.real_norm_sq_eq (activityVector a)

/-- The projection coefficient is proved even for the zero vector.
No nonzero-activity exception removes an inactive receiver or a blank gap. -/
theorem held_projection_identity (a : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    (∑ j, a j ^ 2) • (activitySpan a).starProjection z =
      (∑ j, a j * z j) • activityVector a := by
  have h := Submodule.smul_starProjection_singleton ℝ z (v := activityVector a)
  rw [activityVector_norm_sq] at h
  simpa [activitySpan, PiLp.inner_apply, RCLike.inner_apply, activityVector, mul_comm] using h

/-- CT1 C4's exact complete-II loss spectrum, including its diagonal
and all signed directions: rate m*d_i on span(a), rate m*beta*a_i
on its orthogonal complement. It remains valid when either rate is zero. -/
theorem held_loss_spectral (m β ai : ℝ) (a : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    (WithLp.toLp 2 (coholdLoss m β ai a (fun j ↦ z j)) : EuclideanSpace ℝ (Fin N)) =
      -(m * ((1 - β) * (∑ j, a j ^ 2) + β * ai)) • (activitySpan a).starProjection z -
        (m * β * ai) • (activitySpan a)ᗮ.starProjection z := by
  have hj (j : Fin N) := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v j)
    (held_projection_identity a z)
  rw [(activitySpan a).starProjection_orthogonal_val]
  ext j
  change coholdLoss m β ai a (fun j ↦ z j) j =
    -(m * ((1 - β) * (∑ l, a l ^ 2) + β * ai)) *
      ((activitySpan a).starProjection z) j -
        (m * β * ai) * (z j - ((activitySpan a).starProjection z) j)
  rw [coholdLoss_apply]
  have h := hj j
  change (∑ l, a l ^ 2) * ((activitySpan a).starProjection z) j =
    (∑ l, a l * z l) * a j at h
  linear_combination (m * (1 - β)) * h

end
end MindFormal.ConceptPreparation
