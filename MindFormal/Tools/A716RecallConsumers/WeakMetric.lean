/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.WeakExact
import MindFormal.Tools.A699Shared.MetricExact

/-! The fixed SPD criterion at locally Lipschitz regularity. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped NNReal
open A699Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem metric_form_locally_lipschitz (G : FixedMetric E) {U : Set E} {b : E → E}
    (hb : LocallyLipschitzOn U b) : LocallyLipschitzOn U (G.form b) := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := hb hx
  exact ⟨‖G.dual‖₊ * K, t, ht, G.dual.lipschitzWith.comp_lipschitzOnWith hK⟩

/-- The a.e. Fréchet derivative furnished by local Rademacher represents
the weak derivative of a locally Lipschitz average. Symmetry is needed
only almost everywhere; a C¹ mean or a supplied primitive is not a premise. -/
theorem metric_weak_jacobian (G : FixedMetric E) {U : Set E} {b : E → E}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hb : LocallyLipschitzOn U b) :
    (∃ f : E → ℝ, ∀ x ∈ U, HasGradientAt f (-(G.map.symm (b x))) x) ↔
      ∀ᵐ x ∂μ, x ∈ U → (fderiv ℝ b x).comp G.map.toContinuousLinearMap =
        G.map.toContinuousLinearMap.comp (fderiv ℝ b x).adjoint := by
  have hform := metric_form_locally_lipschitz G hb
  have hd := locally_lipschitz_ae_differentiable (μ := μ) hU hb
  simp_rw [G.hasGradient_iff]
  rw [weak_simply_connected_exact_iff (μ := μ) hU hsc hform]
  constructor
  · intro hc
    filter_upwards [hc, hd] with x hx hdx hxu
    apply (G.closed_iff _).mp
    intro u v
    have hh := hx hxu u v
    rw [G.form_fderiv (hdx hxu)] at hh
    exact hh
  · intro hm
    filter_upwards [hm, hd] with x hx hdx hxu u v
    rw [G.form_fderiv (hdx hxu)]
    exact (G.closed_iff _).mpr (hx hxu) u v

end
end MindFormal.A716RecallConsumers
