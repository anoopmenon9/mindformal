import MindFormal.Tools.MeasurableReflectedODE

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Existence of the additive linearized integral equation, using the existing
finite-coordinate Picard construction with no reflected coordinates. -/
namespace MindFormal.ResponsivePerturbation
noncomputable section
open Set MeasureTheory
open scoped Topology NNReal

/-- A continuous deterministic Jacobian on a compact time interval and any
continuous forcing give a continuous full-vector first-variation solution.
This constructs the integral-equation solution; it does not assume a noisy
state expansion or a distributional representation for that solution. -/
theorem linear_equation_exists {I : Type*} [Fintype I]
    (H : ℝ) (hH : 0 ≤ H) (A : ℝ → (I → ℝ) →L[ℝ] (I → ℝ))
    (hA : Continuous A) (K : ℝ≥0) (hK : ∀ t ∈ Icc (0:ℝ) H, ‖A t‖ ≤ K)
    (w : ℝ → I → ℝ) (hw : Continuous w) (hw0 : w 0 = 0) :
    ∃ z : ℝ → I → ℝ, Continuous z ∧ z 0 = 0 ∧
      ∀ t ∈ Icc (0:ℝ) H, z t = (∫ s in (0:ℝ)..t, A s (z s))+w t := by
  let wH : C(HorizonTime H, I → ℝ) := ⟨fun t ↦ w t,hw.comp continuous_subtype_val⟩
  have hm : Measurable (Function.uncurry (fun t z ↦ A t z)) :=
    ((hA.comp continuous_fst).clm_apply continuous_snd).measurable
  have hL : ∀ t ∈ Icc (0:ℝ) H, LipschitzWith K (fun z ↦ A t z) := by
    intro t ht
    exact (A t).lipschitzWith.weaken (by exact_mod_cast hK t ht)
  have hzero : ∀ t ∈ Icc (0:ℝ) H, ‖A t 0‖ ≤ (0:ℝ) := by simp
  obtain ⟨x,hx,-⟩ := timeReflectedODE_global_lipschitz hH (fun _ : I ↦ false)
    (fun t z ↦ A t z) hm hL 0 hzero 0 wH
  let z : ℝ → I → ℝ := x.IccExtend hH
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
      z t = (∫ s in (0:ℝ)..t, A s (z s))+w t := by
    have hh := congrArg (fun f : C(HorizonTime H,I → ℝ) ↦ f ⟨t,ht⟩) hx
    rw [← Set.IccExtend_val hH x ⟨t,ht⟩] at hh
    funext i
    simpa [timeReflectedPicard,productReflection,timeReflectedInput,
      horizonPrimitive,pathCoordinate,wH,z] using congrFun hh.symm i
  refine ⟨z,(x.IccExtend hH).continuous,?_,he⟩
  simpa [hw0] using he 0 ⟨le_rfl,hH⟩

end
end MindFormal.ResponsivePerturbation
