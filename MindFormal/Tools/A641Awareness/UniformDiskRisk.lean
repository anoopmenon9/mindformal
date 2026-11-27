import MindFormal.Tools.A641Awareness.UniformDiskMoments
import Mathlib.MeasureTheory.Integral.Prod

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.UniformDisk
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

def lineReflection (p : Plane) : Plane ≃ₗᵢ[ℝ] Plane := Submodule.reflection (ℝ ∙ p)

theorem reflection_projection (p z : Plane) (hp : ‖p‖=1) :
    ⟪p,lineReflection p z⟫=⟪p,z⟫ := by
  unfold lineReflection
  rw [Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [hp]
  simp only [one_pow,div_one,two_smul,inner_sub_right,inner_add_right,inner_smul_right,
    real_inner_self_eq_norm_sq,hp,one_pow]
  ring

theorem reflection_distance (p z : Plane) (hp : ‖p‖=1) :
    ‖z-lineReflection p z‖^2=4*(‖z‖^2-⟪p,z⟫^2) := by
  rw [norm_sub_sq_real,(lineReflection p).norm_map]
  unfold lineReflection
  rw [Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [hp]
  simp only [one_pow,div_one,two_smul,inner_sub_right,inner_add_right,inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm]
  ring

theorem paired_loss (p z out : Plane) (hp : ‖p‖=1) :
    2*(‖z‖^2-⟪p,z⟫^2) ≤ ‖out-z‖^2+‖out-lineReflection p z‖^2 := by
  have hh := parallelogram_law_with_norm ℝ (out-z) (out-lineReflection p z)
  have he : (out-z)-(out-lineReflection p z)=lineReflection p z-z := by abel
  rw [he,norm_sub_rev,reflection_distance p z hp] at hh
  nlinarith only [hh,sq_nonneg ‖(out-z)+(out-lineReflection p z)‖]

variable {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]

/-- The entire repeated-kind channel, any number of copies and any
target-independent randomization, factors through the one exact projection.
Reflection pairs the actual uniform disk draws; no conditional-mean or
Bayes-risk conclusion is supplied. -/
theorem homogeneous_floor (p : Plane) (hp : ‖p‖=1) (out : ℝ → Ξ → Plane)
    (hi : Integrable (fun z : Plane × Ξ ↦ ‖out ⟪p,z.1⟫ z.2-z.1‖^2) (measure.prod ν)) :
    1 ≤ ∫ z : Plane × Ξ,‖out ⟪p,z.1⟫ z.2-z.1‖^2 ∂measure.prod ν := by
  let R := Prod.map (lineReflection p) (id : Ξ → Ξ)
  let loss := fun z : Plane × Ξ ↦ ‖out ⟪p,z.1⟫ z.2-z.1‖^2
  have hR : MeasurePreserving R (measure.prod ν) (measure.prod ν) :=
    (isometry_preserving (lineReflection p)).prod (MeasurePreserving.id ν)
  have he : MeasurableEmbedding R :=
    (lineReflection p).toHomeomorph.measurableEmbedding.prodMap MeasurableEmbedding.id
  have href := hR.integral_comp he loss
  have hiR : Integrable (fun z ↦ loss (R z)) (measure.prod ν) :=
    hR.integrable_comp_of_integrable hi
  have hpoint (z : Plane × Ξ) :
      2*(‖z.1‖^2-⟪p,z.1⟫^2) ≤ loss z+loss (R z) := by
    simpa only [loss,R,Prod.map_fst,Prod.map_snd,id_eq,reflection_projection p _ hp] using
      paired_loss p z.1 (out ⟪p,z.1⟫ z.2) hp
  have hiF := ((square_integrable.sub (unit_square_integrable p hp)).const_mul 2).comp_fst ν
  have hbound := integral_mono hiF (hi.add hiR) hpoint
  change (∫ z : Plane × Ξ,2*(‖z.1‖^2-⟪p,z.1⟫^2) ∂measure.prod ν) ≤
    (∫ z,loss z+loss (R z) ∂measure.prod ν) at hbound
  rw [integral_add hi hiR,href] at hbound
  have hmoment : (∫ z : Plane × Ξ,2*(‖z.1‖^2-⟪p,z.1⟫^2) ∂measure.prod ν)=2 := by
    rw [integral_fun_fst (fun z : Plane ↦ 2*(‖z‖^2-⟪p,z⟫^2))]
    simp only [probReal_univ,one_smul,integral_const_mul,
      integral_sub square_integrable (unit_square_integrable p hp),radial_square,unit_square p hp]
    norm_num
  rw [hmoment] at hbound
  linarith

/-- Infinite-risk estimators are included. Nonintegrable squared loss is
kept as an extended nonnegative expectation, never assigned Bochner zero. -/
theorem homogeneous_floor_extended (p : Plane) (hp : ‖p‖=1) (out : ℝ → Ξ → Plane)
    (hm : Measurable (fun z : Plane × Ξ ↦ out ⟪p,z.1⟫ z.2)) :
    1 ≤ ∫⁻ z : Plane × Ξ,ENNReal.ofReal (‖out ⟪p,z.1⟫ z.2-z.1‖^2) ∂measure.prod ν := by
  by_cases hinf : (∫⁻ z : Plane × Ξ,ENNReal.ofReal (‖out ⟪p,z.1⟫ z.2-z.1‖^2)
      ∂measure.prod ν)=⊤
  · rw [hinf]
    exact le_top
  · have hi : Integrable (fun z : Plane × Ξ ↦ ‖out ⟪p,z.1⟫ z.2-z.1‖^2) (measure.prod ν) := by
      have h := integrable_toReal_of_lintegral_ne_top
        (((hm.sub measurable_fst).norm.pow_const 2).ennreal_ofReal.aemeasurable) hinf
      simpa only [ENNReal.toReal_ofReal (sq_nonneg _),Pi.sub_apply] using h
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _)]
    exact (show (1:ENNReal)=ENNReal.ofReal (1:ℝ) by norm_num).trans_le
      (ENNReal.ofReal_le_ofReal (homogeneous_floor ν p hp out hi))

end
end MindFormal.A641Awareness.UniformDisk
