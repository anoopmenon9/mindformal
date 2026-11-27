import MindFormal.Tools.A699Shared.SmoothPeriods
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Gradient.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A fixed symmetric positive definite invertible metric on learned
coordinates. In finite dimension this is precisely a fixed SPD matrix;
the inverse is part of the linear equivalence, not an integrability premise. -/
structure FixedMetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  map : E ≃L[ℝ] E
  symmetric : map.toContinuousLinearMap.IsSymmetric
  positive : ∀ x : E, x ≠ 0 → 0 < inner ℝ x (map x)

namespace FixedMetric

/-- Every finite-dimensional SPD operator supplies the fixed metric;
invertibility is derived from positivity rather than imposed separately. -/
def ofPositive [FiniteDimensional ℝ E] (G : E →L[ℝ] E)
    (hs : G.IsSymmetric) (hp : ∀ x : E, x ≠ 0 → 0 < inner ℝ x (G x)) : FixedMetric E := by
  have hi : Function.Injective G := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change G x = 0 at hx
    by_contra hn
    have hpos := hp x hn
    rw [hx, inner_zero_right] at hpos
    exact (lt_irrefl 0) hpos
  let e := (LinearEquiv.ofBijective G.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  exact ⟨e, hs, hp⟩

def dual (G : FixedMetric E) : E →L[ℝ] E →L[ℝ] ℝ :=
  -(innerSL ℝ).comp G.map.symm.toContinuousLinearMap

/-- The complete metric-weighted one-form `-G⁻¹ b · dx`. -/
def form (G : FixedMetric E) (b : E → E) : E → E →L[ℝ] ℝ := fun x ↦ G.dual (b x)

omit [CompleteSpace E] in
theorem form_apply (G : FixedMetric E) (b : E → E) (x v : E) :
    G.form b x v = -inner ℝ (G.map.symm (b x)) v := rfl

omit [CompleteSpace E] in
theorem inverse_inner (G : FixedMetric E) (u v : E) :
    inner ℝ (G.map.symm u) (G.map v) = inner ℝ u v := by
  have h := G.symmetric (G.map.symm u) v
  change inner ℝ (G.map (G.map.symm u)) v = inner ℝ (G.map.symm u) (G.map v) at h
  simpa using h.symm

omit [CompleteSpace E] in
theorem form_fderiv (G : FixedMetric E) {b : E → E} {x : E}
    (hb : DifferentiableAt ℝ b x) :
    fderiv ℝ (G.form b) x = G.dual.comp (fderiv ℝ b x) :=
  (G.dual.hasFDerivAt.comp x hb.hasFDerivAt).fderiv

/-- Symmetry of the full one-form derivative is exactly `Db G = G Db*`.
On real Euclidean coordinates the adjoint is matrix transpose. All
derivatives here are derivatives of the complete averaged function. -/
theorem closed_iff (G : FixedMetric E) (D : E →L[ℝ] E) :
    (∀ u v, G.dual (D u) v = G.dual (D v) u) ↔
      D.comp G.map.toContinuousLinearMap = G.map.toContinuousLinearMap.comp D.adjoint := by
  have heq : (D.comp G.map.toContinuousLinearMap).IsSymmetric ↔
      D.comp G.map.toContinuousLinearMap = G.map.toContinuousLinearMap.comp D.adjoint := by
    constructor
    · intro h
      have he := h.clm_adjoint_eq
      rw [ContinuousLinearMap.adjoint_comp, G.symmetric.clm_adjoint_eq] at he
      exact he.symm
    · intro h
      apply (ContinuousLinearMap.eq_adjoint_iff _ _).mp
      rw [ContinuousLinearMap.adjoint_comp, G.symmetric.clm_adjoint_eq]
      exact h
  rw [← heq]
  constructor
  · intro h u v
    have hh := h (G.map u) (G.map v)
    change -inner ℝ (G.map.symm (D (G.map u))) (G.map v) =
      -inner ℝ (G.map.symm (D (G.map v))) (G.map u) at hh
    rw [G.inverse_inner, G.inverse_inner] at hh
    change inner ℝ (D (G.map u)) v = inner ℝ u (D (G.map v))
    rw [real_inner_comm (D (G.map v)) u]
    linarith
  · intro h u v
    have hh := h (G.map.symm u) (G.map.symm v)
    change inner ℝ (D (G.map (G.map.symm u))) (G.map.symm v) =
      inner ℝ (G.map.symm u) (D (G.map (G.map.symm v))) at hh
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hh
    change -inner ℝ (G.map.symm (D u)) v = -inner ℝ (G.map.symm (D v)) u
    have hleft := G.inverse_inner (D u) (G.map.symm v)
    have hright := G.inverse_inner (D v) (G.map.symm u)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hleft hright
    rw [hleft, hright, real_inner_comm (G.map.symm u) (D v)]
    linarith

theorem hasGradient_iff (G : FixedMetric E) (b : E → E) (F : E → ℝ) (x : E) :
    HasGradientAt F (-(G.map.symm (b x))) x ↔ HasFDerivAt F (G.form b x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : (toDual ℝ E) (-(G.map.symm (b x))) = G.form b x := by
    ext v
    simp [form_apply, InnerProductSpace.toDual_apply_apply]
  rw [he]

/-- Full-domain fixed-metric exactness for a continuous specified average.
No curl surrogate replaces periods when the domain has holes. -/
theorem potential_iff_periods (G : FixedMetric E) {U : Set E} {b : E → E}
    (hU : IsOpen U) (hc : IsConnected U) (hb : ContinuousOn b U) :
    (∃ F : E → ℝ, ∀ x ∈ U, HasGradientAt F (-(G.map.symm (b x))) x) ↔
      ZeroPeriods U (G.form b) := by
  simp_rw [G.hasGradient_iff]
  exact exact_iff_zeroPeriods hU hc (G.dual.continuous.comp_continuousOn hb)

theorem potential_contDiff (G : FixedMetric E) {U : Set E} {b : E → E} {F : E → ℝ}
    (hU : IsOpen U) (hb : ContinuousOn b U)
    (hF : ∀ x ∈ U, HasGradientAt F (-(G.map.symm (b x))) x) :
    ContDiffOn ℝ 1 F U :=
  primitive_contDiff hU (G.dual.continuous.comp_continuousOn hb)
    (fun x hx ↦ (G.hasGradient_iff b F x).mp (hF x hx))

theorem potential_equation (G : FixedMetric E) {b : E → E} {F : E → ℝ} {x : E}
    (hF : HasGradientAt F (-(G.map.symm (b x))) x) : b x = -G.map (gradient F x) := by
  rw [hF.gradient]
  simp

/-- Poincaré equivalence on the full simply connected open domain, with
the fixed metric and the whole Jacobian `Db G = G Db*`. Differentiability
of the complete average suffices; the printed C¹ branch is included. -/
theorem potential_iff_jacobian (G : FixedMetric E) {U : Set E} {b : E → E}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hb : DifferentiableOn ℝ b U) :
    (∃ F : E → ℝ, ∀ x ∈ U, HasGradientAt F (-(G.map.symm (b x))) x) ↔
      ∀ x ∈ U, (fderiv ℝ b x).comp G.map.toContinuousLinearMap =
        G.map.toContinuousLinearMap.comp (fderiv ℝ b x).adjoint := by
  simp_rw [G.hasGradient_iff]
  have hf : DifferentiableOn ℝ (G.form b) U :=
    G.dual.differentiable.comp_differentiableOn hb
  rw [simply_connected_exact_iff hU hsc hf]
  apply forall₂_congr
  intro x hx
  rw [G.form_fderiv ((hb x hx).differentiableAt (hU.mem_nhds hx))]
  exact G.closed_iff _

/-- Along a solution of the specified closed average, its potential has
the exact nonpositive derivative `-grad V · G grad V`. This gives descent,
without asserting a lower bound, minimizer or stochastic reversibility. -/
theorem potential_descent (G : FixedMetric E) {b : E → E} {F : E → ℝ}
    {w : ℝ → E} {t : ℝ}
    (hF : HasGradientAt F (-(G.map.symm (b (w t)))) (w t))
    (hw : HasDerivAt w (b (w t)) t) :
    HasDerivAt (F ∘ w)
      (-inner ℝ (-(G.map.symm (b (w t)))) (G.map (-(G.map.symm (b (w t)))))) t ∧
      -inner ℝ (-(G.map.symm (b (w t)))) (G.map (-(G.map.symm (b (w t))))) ≤ 0 := by
  constructor
  · convert hF.hasFDerivAt.comp_hasDerivAt t hw using 1
    simp [InnerProductSpace.toDual_apply_apply]
  · apply neg_nonpos.mpr
    by_cases h : -(G.map.symm (b (w t))) = 0
    · simp [h]
    · exact (G.positive _ h).le

end FixedMetric
end
end MindFormal.A699Shared
