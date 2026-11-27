import MindFormal.Tools.A641Awareness.UniformDisk

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.UniformDisk
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

def diagonal : Plane := WithLp.toLp 2 ![1,1]
def axis : Plane := WithLp.toLp 2 ![1,0]
def swap : Plane ≃ₗᵢ[ℝ] Plane := Submodule.reflection (ℝ ∙ diagonal)
def flip : Plane ≃ₗᵢ[ℝ] Plane := Submodule.reflection (ℝ ∙ axis)

theorem swap_apply (z : Plane) : swap z=WithLp.toLp 2 ![z 1,z 0] := by
  have hn : ‖diagonal‖^2=2 := by rw [plane_norm]; norm_num [diagonal]
  change (Submodule.reflection (ℝ ∙ diagonal)) z=_
  rw [Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [hn]
  ext i
  fin_cases i <;> simp [plane_inner,diagonal] <;> ring

theorem flip_apply (z : Plane) : flip z=WithLp.toLp 2 ![z 0,-z 1] := by
  have hn : ‖axis‖^2=1 := by rw [plane_norm]; norm_num [axis]
  change (Submodule.reflection (ℝ ∙ axis)) z=_
  rw [Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [hn]
  ext i
  fin_cases i
  all_goals simp [plane_inner,axis]
  all_goals ring

theorem coordinate_square_integrable (i : Fin 2) :
    Integrable (fun z : Plane ↦ (z i)^2) measure := by
  apply square_integrable.mono' (by fun_prop)
  exact .of_forall fun z ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),plane_norm]
    fin_cases i
    · change (z 0)^2 ≤ (z 0)^2+(z 1)^2
      exact le_add_of_nonneg_right (sq_nonneg _)
    · change (z 1)^2 ≤ (z 0)^2+(z 1)^2
      exact le_add_of_nonneg_left (sq_nonneg _)

theorem cross_integrable : Integrable (fun z : Plane ↦ z 0*z 1) measure := by
  apply square_integrable.mono' (by fun_prop)
  exact .of_forall fun z ↦ by
    rw [Real.norm_eq_abs,plane_norm]
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg (z 0+z 1),sq_nonneg (z 0-z 1)]

theorem coordinate_square : (∫ z : Plane,(z 0)^2 ∂measure)=1 ∧
    (∫ z : Plane,(z 1)^2 ∂measure)=1 := by
  have hs := (isometry_preserving swap).integral_comp swap.toHomeomorph.measurableEmbedding
    (fun z : Plane ↦ (z 0)^2)
  simp only [swap_apply,WithLp.ofLp_toLp,Matrix.cons_val_zero] at hs
  have ht := radial_square
  simp_rw [plane_norm] at ht
  rw [integral_add (coordinate_square_integrable 0) (coordinate_square_integrable 1)] at ht
  constructor <;> linarith

theorem cross : (∫ z : Plane,z 0*z 1 ∂measure)=0 := by
  have hs := (isometry_preserving flip).integral_comp flip.toHomeomorph.measurableEmbedding
    (fun z : Plane ↦ z 0*z 1)
  simp only [flip_apply,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,mul_neg,integral_neg] at hs
  linarith

theorem unit_square (p : Plane) (hp : ‖p‖=1) :
    (∫ z : Plane,⟪p,z⟫^2 ∂measure)=1 := by
  have he (z : Plane) : ⟪p,z⟫^2=(p 0)^2*(z 0)^2+
      (p 1)^2*(z 1)^2+(2*p 0*p 1)*(z 0*z 1) := by rw [plane_inner]; ring
  have h0 : Integrable (fun z : Plane ↦ (p 0)^2*(z 0)^2) measure :=
    (coordinate_square_integrable 0).const_mul _
  have h1 : Integrable (fun z : Plane ↦ (p 1)^2*(z 1)^2) measure :=
    (coordinate_square_integrable 1).const_mul _
  have hc : Integrable (fun z : Plane ↦ (2*p 0*p 1)*(z 0*z 1)) measure :=
    cross_integrable.const_mul _
  have h01 : Integrable (fun z : Plane ↦ (p 0)^2*(z 0)^2+(p 1)^2*(z 1)^2) measure :=
    h0.add h1
  simp_rw [he]
  rw [integral_add h01 hc,integral_add h0 h1,
    integral_const_mul,integral_const_mul,integral_const_mul,
    coordinate_square.1,coordinate_square.2,cross]
  have hn := plane_norm p
  rw [hp] at hn
  nlinarith only [hn]

theorem unit_square_integrable (p : Plane) (hp : ‖p‖=1) :
    Integrable (fun z : Plane ↦ ⟪p,z⟫^2) measure := by
  apply square_integrable.mono' (by fun_prop)
  exact .of_forall fun z ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hh := abs_real_inner_le_norm p z
    rw [hp,one_mul] at hh
    nlinarith only [hh,abs_nonneg ⟪p,z⟫,norm_nonneg z,sq_abs ⟪p,z⟫]

end
end MindFormal.A641Awareness.UniformDisk
