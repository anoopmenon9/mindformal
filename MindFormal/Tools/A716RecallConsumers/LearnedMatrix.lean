/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A699Shared.MetricExact
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The metric criterion in the actual finite learned-coordinate matrix. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set InnerProductSpace
open A699Shared

variable {J : Type*} [Fintype J]

def learnedMatrix (L : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) : Matrix J J ℝ := by
  classical
  exact LinearMap.toMatrix (EuclideanSpace.basisFun J ℝ).toBasis
    (EuclideanSpace.basisFun J ℝ).toBasis L.toLinearMap

@[simp] theorem learnedMatrix_id [DecidableEq J] :
    learnedMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ J)) = 1 := by
  classical
  ext i j
  simp [learnedMatrix, LinearMap.toMatrix_apply, Matrix.one_apply]

theorem learnedMatrix_comp (L K : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) :
    learnedMatrix (L.comp K) = learnedMatrix L * learnedMatrix K := by
  classical
  unfold learnedMatrix
  exact LinearMap.toMatrix_comp _ _ _ L.toLinearMap K.toLinearMap

theorem learnedMatrix_adjoint (L : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) :
    learnedMatrix L.adjoint = (learnedMatrix L).transpose := by
  classical
  unfold learnedMatrix
  rw [← ContinuousLinearMap.adjoint_toLinearMap,
    LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun J ℝ) (EuclideanSpace.basisFun J ℝ)]
  rfl

theorem learnedMatrix_injective : Function.Injective (learnedMatrix (J := J)) := by
  classical
  intro L K h
  unfold learnedMatrix at h
  have he := (LinearMap.toMatrix (EuclideanSpace.basisFun J ℝ).toBasis
    (EuclideanSpace.basisFun J ℝ).toBasis).injective h
  exact ContinuousLinearMap.coe_injective he

theorem metric_matrix_iff (G : FixedMetric (EuclideanSpace ℝ J))
    (D : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) :
    D.comp G.map.toContinuousLinearMap = G.map.toContinuousLinearMap.comp D.adjoint ↔
      learnedMatrix D * learnedMatrix G.map.toContinuousLinearMap =
        learnedMatrix G.map.toContinuousLinearMap * (learnedMatrix D).transpose := by
  rw [← learnedMatrix_comp, ← learnedMatrix_adjoint, ← learnedMatrix_comp]
  exact learnedMatrix_injective.eq_iff.symm

end
end MindFormal.A716RecallConsumers
