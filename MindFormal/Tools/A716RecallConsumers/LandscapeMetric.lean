/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A699Shared.MetricExact

/-! The identity specialization and the potential's solution derivative. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set InnerProductSpace
open A699Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def identityMetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : FixedMetric E :=
  FixedMetric.ofPositive (ContinuousLinearMap.id ℝ E) (fun _ _ ↦ rfl)
    (fun _ hx ↦ real_inner_self_pos.mpr hx)

@[simp] theorem identityMetric_apply (x : E) : (identityMetric E).map x = x := rfl
@[simp] theorem identityMetric_map : (identityMetric E).map.toContinuousLinearMap =
    ContinuousLinearMap.id ℝ E := rfl
@[simp] theorem identityMetric_inverse_apply (x : E) : (identityMetric E).map.symm x = x := by
  have h := (identityMetric E).map.apply_symm_apply x
  simpa only [identityMetric_apply] using h

theorem landscape_descent (G : FixedMetric E) {b : E → E} {f : E → ℝ}
    {U : Set E} (hf : ∀ z ∈ U, HasGradientAt f (-(G.map.symm (b z))) z)
    {w : ℝ → E} {t : ℝ} (hwt : w t ∈ U) (hw : HasDerivAt w (b (w t)) t) :
    HasDerivAt (f ∘ w) (-inner ℝ (gradient f (w t)) (G.map (gradient f (w t)))) t ∧
      -inner ℝ (gradient f (w t)) (G.map (gradient f (w t))) ≤ 0 := by
  have hF := hf (w t) hwt
  simpa only [hF.gradient] using G.potential_descent hF hw

end
end MindFormal.A716RecallConsumers
