import MindFormal.Chapters.Ch12.StationaryWriterRows.Moments
import MindFormal.Tools.StationaryWriterRows.Singular
set_option linter.style.header false

namespace MindFormal.StationaryWriterRows
noncomputable section
open WithLp
open scoped NNReal
variable {N : ℕ}

/-- The same row operator in Euclidean coordinates. The only change is the
norm on the finite coordinate vector, from Pi's sup norm to the 2-norm. -/
def euclideanRow (A : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap ∘ₗ A ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap

theorem euclideanRow_bijective (A : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hA : Function.Bijective A) : Function.Bijective (euclideanRow A) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.bijective.comp
    (hA.comp (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).bijective)

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- U3 at the supplied native statistics. Sharpness is proved by actual
right singular vectors of this matrix; no arbitrary bounding constants or
fixed-gain invertibility premise is introduced. -/
theorem native_sharp_norm (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) (proposed : Fin N → ℝ)
    (hA : Function.Bijective
      (rowMap ((nativeRow E i).G E.ground.μ).mulVecLin
        ((nativeRow E i).d E.ground.μ i) E.mind.drift.β)) :
    let R := nativeRow E i
    let μ := E.ground.μ
    let A := euclideanRow (rowMap (R.G μ).mulVecLin (R.d μ i) E.mind.drift.β)
    let error := toLp 2 (R.mean μ - proposed)
    let residual := toLp 2 (rowResidual (R.G μ).mulVecLin (R.d μ i) E.mind.drift.β
      (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) proposed)
    ‖residual‖ / A.singularValues 0 ≤ ‖error‖ ∧
      ‖error‖ ≤ ‖residual‖ / A.singularValues
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) ∧
      (residual = 0 ↔ error = 0) ∧
      (∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧
        ‖A v‖ / A.singularValues 0 = ‖v‖) ∧
      (∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧
        ‖v‖ = ‖A v‖ / A.singularValues
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1)) := by
  dsimp only
  apply sharp_residual_bounds _ (euclideanRow_bijective _ hA)
  · simpa using (show 0 < N from Nat.zero_lt_of_lt i.isLt)
  · exact congrArg (toLp 2) (native_residual E t i H proposed).2.1

end
end MindFormal.StationaryWriterRows
