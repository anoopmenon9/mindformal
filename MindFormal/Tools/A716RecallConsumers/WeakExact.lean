/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.WeakPrimitive
import Mathlib.Topology.Compactness.Lindelof

/-! Exactness on the full simply connected open domain under local Lipschitz regularity. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem locally_lipschitz_ball {U : Set E} {f : E → F}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) {x : E} (hx : x ∈ U) :
    ∃ K : ℝ≥0, ∃ R : ℝ, 0 < R ∧ ball x R ⊆ U ∧ LipschitzOnWith K f (ball x R) := by
  obtain ⟨K, t, ht, hK⟩ := hf hx
  rw [hU.nhdsWithin_eq hx] at ht
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hU.mem_nhds hx))
  exact ⟨K, R, hR, fun _ hy ↦ (hsub hy).2, hK.mono (fun _ hy ↦ (hsub hy).1)⟩

/-- Local Rademacher on an arbitrary open domain. A countable subcover
combines the local null sets; no uncountable intersection is taken. -/
theorem locally_lipschitz_ae_differentiable {U : Set E} {f : E → F}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x := by
  classical
  choose K R hR hsub hK using fun x : U ↦ locally_lipschitz_ball hU hf x.property
  obtain ⟨s, hs, hcover⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    (fun x : U ↦ ball (x : E) (R x)) (fun _ ↦ isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hR ⟨x, hx⟩)⟩)
  have hall : ∀ᵐ z ∂μ, ∀ i ∈ s, z ∈ ball (i : E) (R i) → DifferentiableAt ℝ f z := by
    apply (ae_ball_iff hs).mpr
    intro i _
    filter_upwards [(hK i).ae_differentiableWithinAt_of_mem (μ := μ)] with z hz hzi
    exact (hz hzi).differentiableAt (isOpen_ball.mem_nhds hzi)
  filter_upwards [hall] with z hz hzu
  obtain ⟨i, his, hzi⟩ := mem_iUnion₂.mp (hcover hzu)
  exact hz i his hzi

theorem weak_primitive_closed {U : Set E} {ω : E → E →L[ℝ] ℝ}
    (hU : IsOpen U) (hω : LocallyLipschitzOn U ω) {f : E → ℝ}
    (hf : ∀ x ∈ U, HasFDerivAt f (ω x) x) :
    ∀ᵐ x ∂μ, x ∈ U → ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u := by
  filter_upwards [locally_lipschitz_ae_differentiable (μ := μ) hU hω] with x hx hxu u v
  have he : ∀ᶠ y in 𝓝 x, HasFDerivAt f (ω y) y := by
    filter_upwards [hU.mem_nhds hxu] with y hy using hf y hy
  exact second_derivative_symmetric_of_eventually_of_real he (hx hxu).hasFDerivAt u v

theorem weak_simply_connected_primitive {U : Set E} {ω : E → E →L[ℝ] ℝ}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hω : LocallyLipschitzOn U ω)
    (hclosed : ∀ᵐ x ∂μ, x ∈ U → ∀ u v,
      fderiv ℝ ω x u v = fderiv ℝ ω x v u) :
    ∃ f : E → ℝ, ∀ x ∈ U, HasFDerivAt f (ω x) x := by
  apply A699Shared.global_primitive_of_local hU hsc
  intro x hx
  obtain ⟨K, R, hR, hsub, hK⟩ := locally_lipschitz_ball hU hω hx
  have hc : ∀ᵐ z ∂μ, z ∈ ball x R → ∀ u v,
      fderiv ℝ ω z u v = fderiv ℝ ω z v u :=
    hclosed.mono fun z hz hzb ↦ hz (hsub hzb)
  obtain ⟨f, hf⟩ := lipschitz_ball_primitive hR hK hc
  refine ⟨R / 2, half_pos hR, ?_, f, hf⟩
  exact (ball_subset_ball (by linarith : R / 2 ≤ R)).trans hsub

/-- A locally Lipschitz one-form is exact on the entire simply connected
open domain iff its almost-everywhere derivative is symmetric. -/
theorem weak_simply_connected_exact_iff {U : Set E} {ω : E → E →L[ℝ] ℝ}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hω : LocallyLipschitzOn U ω) :
    (∃ f : E → ℝ, ∀ x ∈ U, HasFDerivAt f (ω x) x) ↔
      ∀ᵐ x ∂μ, x ∈ U → ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u :=
  ⟨fun ⟨_, hf⟩ ↦ weak_primitive_closed hU hω hf,
    weak_simply_connected_primitive hU hsc hω⟩

end
end MindFormal.A716RecallConsumers
