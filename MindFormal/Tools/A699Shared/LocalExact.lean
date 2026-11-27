import MindFormal.Tools.A699Shared.PrimitivePatches
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {ω : E → E →L[ℝ] ℝ}

/-- Globalizes local differentiable primitives on the full simply
connected open domain. This is the monodromy step; it accepts arbitrary
open domains and uses no contraction or star-shaped assumption. -/
theorem global_primitive_of_local (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hloc : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧
      ∃ f : E → ℝ, ∀ y ∈ ball x r, HasFDerivAt f (ω y) y) :
    ∃ F : E → ℝ, ∀ x ∈ U, HasFDerivAt F (ω x) x := by
  classical
  let : SimplyConnectedSpace U := hsc
  let : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  choose radius hrad hsub f hf using fun x : U ↦ hloc x x.property
  let P : PrimitivePatches U := {
    domain := fun i ↦ Subtype.val ⁻¹' ball (i : E) (radius i)
    open_domain := fun i ↦ isOpen_ball.preimage continuous_subtype_val
    center_mem := fun i ↦ mem_ball_self (hrad i)
    potential := fun i y ↦ f i y
    transition_const := by
      intro i j x hx
      let S := ball (i : E) (radius i) ∩ ball (j : E) (radius j)
      have hS : IsOpen S := isOpen_ball.inter isOpen_ball
      have hcS : Convex ℝ S := (convex_ball _ _).inter (convex_ball _ _)
      have hd (z : E) (hz : z ∈ S) :
          HasFDerivAt (fun y ↦ f i y - f j y) (0 : E →L[ℝ] ℝ) z := by
        convert (hf i z hz.1).sub (hf j z hz.2) using 1
        simp
      have hn : Subtype.val ⁻¹' S ∈ 𝓝 x :=
        (hS.preimage continuous_subtype_val).mem_nhds hx
      filter_upwards [hn] with y hy
      exact hS.is_const_of_fderiv_eq_zero hcS.isPreconnected
        (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hd z hz).fderiv) hy hx }
  obtain ⟨g, hg⟩ := P.global_primitive
  let F : E → ℝ := Function.extend Subtype.val g (fun _ ↦ 0)
  have he (x : U) : F x = g x := Subtype.val_injective.extend_apply g (fun _ ↦ 0) x
  refine ⟨F, ?_⟩
  intro x hx
  let z : U := ⟨x, hx⟩
  have hlocg := hg z z (P.center_mem z)
  have heqSub : ∀ᶠ y : U in 𝓝 z,
      F y = f z y + (F x - f z x) := by
    filter_upwards [hlocg] with y hy
    change g y - f z y = g z - f z x at hy
    rw [he y, show F x = g z from he z]
    linarith
  have heq := (eventually_nhds_subtype_iff U z
    (fun y ↦ F y = f z y + (F x - f z x))).mp heqSub
  rw [hU.nhdsWithin_eq hx] at heq
  exact HasFDerivAt.congr_of_eventuallyEq
    ((hf z x (mem_ball_self (hrad z))).add_const (F x - f z x)) heq

/-- Poincaré exactness for a closed differentiable real one-form on a
simply connected open domain. Local segment-integral primitives are
constructed on balls, then glued by the covering theorem above. Consumers
instantiate the one-form with the complete fixed-metric average, including
every derivative of its conditional experience distribution. -/
theorem simply_connected_primitive (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hω : DifferentiableOn ℝ ω U)
    (hclosed : ∀ x ∈ U, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u) :
    ∃ F : E → ℝ, ∀ x ∈ U, HasFDerivAt F (ω x) x := by
  apply global_primitive_of_local hU hsc
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨f, hf⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball (hω.mono hball) (fun z hz ↦ hclosed z (hball hz))
  exact ⟨r, hr, hball, f, hf⟩

/-- A differentiable one-form which is the derivative of a potential
is closed. Only the actual complete one-form is differentiated. -/
theorem primitive_closed (hU : IsOpen U) (hω : DifferentiableOn ℝ ω U)
    {F : E → ℝ} (hF : ∀ x ∈ U, HasFDerivAt F (ω x) x) :
    ∀ x ∈ U, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u := by
  intro x hx u v
  have he : ∀ᶠ y in 𝓝 x, HasFDerivAt F (ω y) y := by
    filter_upwards [hU.mem_nhds hx] with y hy using hF y hy
  exact second_derivative_symmetric_of_eventually_of_real he
    ((hω x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt u v

theorem simply_connected_exact_iff (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hω : DifferentiableOn ℝ ω U) :
    (∃ F : E → ℝ, ∀ x ∈ U, HasFDerivAt F (ω x) x) ↔
      ∀ x ∈ U, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u :=
  ⟨fun ⟨_, hF⟩ ↦ primitive_closed hU hω hF,
    simply_connected_primitive hU hsc hω⟩

end
end MindFormal.A699Shared
