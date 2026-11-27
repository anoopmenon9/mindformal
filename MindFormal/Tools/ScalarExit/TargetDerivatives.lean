import MindFormal.Tools.ScalarExit.LogDerivatives
import MindFormal.Tools.ScalarExit.Erfi
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set

/-- The two-variable chain rule, with both partials computed from the same
Fréchet derivative. Separate partial differentiability is not substituted. -/
theorem joint_derivative_comp (f : ℝ × ℝ → ℝ) (u v : ℝ → ℝ)
    {x du dv : ℝ} (hf : DifferentiableAt ℝ f (u x,v x))
    (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x) :
    HasDerivAt (fun y ↦ f (u y,v y))
      (deriv (fun z ↦ f (z,v x)) (u x)*du+
        deriv (fun z ↦ f (u x,z)) (v x)*dv) x := by
  have h1 := hf.hasFDerivAt.comp_hasDerivAt (u x)
    ((hasDerivAt_id (u x)).prodMk (hasDerivAt_const (u x) (v x)))
  have h2 := hf.hasFDerivAt.comp_hasDerivAt (v x)
    ((hasDerivAt_const (v x) (u x)).prodMk (hasDerivAt_id (v x)))
  simp only [Function.comp_def,id] at h1 h2
  have hh := hf.hasFDerivAt.comp_hasDerivAt x (hu.prodMk hv)
  convert hh using 1
  · rfl
  · rw [h1.deriv,h2.deriv]
    have hp : (du,dv)=du • ((1:ℝ),0)+dv • ((0:ℝ),1) := by ext <;> simp
    rw [hp,map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    ring

/-- Joint regularity follows from the exact erfi primitive, including the
moving endpoint; the single-variable partials alone would not suffice. -/
theorem mass_joint_differentiable {K : ℝ} (hK : 0<K) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ mass K p.1 p.2) := by
  have he (d L : ℝ) : mass K d L=scalePrimitive K (-d) L-scalePrimitive K (-d) 0 := by
    rw [← scale_eq_primitive hK]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp [density]
    congr 1
    ring
  simp only [he,scalePrimitive]
  have herfi : Differentiable ℝ erfi := fun z ↦ (erfi_derivative z).differentiableAt
  fun_prop

theorem accuracy_joint_differentiable {K d L : ℝ} (hK : 0<K) (hL : 0<L) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ accuracy K p.1 p.2) (d,L) := by
  have hp := mass_joint_differentiable hK
  have hm : Differentiable ℝ (fun p : ℝ × ℝ ↦ mass K (-p.1) p.2) :=
    hp.comp (show Differentiable ℝ (fun p : ℝ × ℝ ↦ (-p.1,p.2)) by fun_prop)
  unfold accuracy
  simp only [div_eq_mul_inv]
  exact (hp (d,L)).mul ((differentiableAt_inv
    (ne_of_gt (add_pos (mass_pos K d hL) (mass_pos K (-d) hL)))).comp
      (d,L) ((hp.add hm) (d,L)))

/-- OC1.10's two target derivatives retain the prescribed matched-total
preparation, so each changes both discrimination and the boundary lead. -/
theorem gap_target_derivatives {K a t₁ t₂ : ℝ} (hK : 0<K)
    (hL : 0<2*a-(t₁+t₂)) (F : ℝ → ℝ)
    (hF : DifferentiableAt ℝ F (2*a-(t₁+t₂))) :
    HasDerivAt (fun q ↦ F (2*a-(q+t₂))-accuracy K (q-t₂) (2*a-(q+t₂)))
      (-deriv F (2*a-(t₁+t₂))+deriv (accuracy K (t₁-t₂)) (2*a-(t₁+t₂))-
        deriv (fun d ↦ accuracy K d (2*a-(t₁+t₂))) (t₁-t₂)) t₁ ∧
    HasDerivAt (fun q ↦ F (2*a-(t₁+q))-accuracy K (t₁-q) (2*a-(t₁+q)))
      (-deriv F (2*a-(t₁+t₂))+deriv (accuracy K (t₁-t₂)) (2*a-(t₁+t₂))+
        deriv (fun d ↦ accuracy K d (2*a-(t₁+t₂))) (t₁-t₂)) t₂ := by
  have hL1 : HasDerivAt (fun q : ℝ ↦ 2*a-(q+t₂)) (-1) t₁ := by
    simpa only [id,neg_mul,one_mul] using ((hasDerivAt_id t₁).add_const t₂).const_sub (2*a)
  have hL2 : HasDerivAt (fun q : ℝ ↦ 2*a-(t₁+q)) (-1) t₂ := by
    simpa only [id,neg_mul,one_mul] using ((hasDerivAt_id t₂).const_add t₁).const_sub (2*a)
  have hf := accuracy_joint_differentiable (d := t₁-t₂) hK hL
  have h1 := joint_derivative_comp (fun p ↦ accuracy K p.1 p.2)
    (fun q ↦ q-t₂) (fun q ↦ 2*a-(q+t₂)) hf ((hasDerivAt_id t₁).sub_const t₂) hL1
  have h2 := joint_derivative_comp (fun p ↦ accuracy K p.1 p.2)
    (fun q ↦ t₁-q) (fun q ↦ 2*a-(t₁+q)) hf ((hasDerivAt_id t₂).const_sub t₁) hL2
  constructor
  · convert (hF.hasDerivAt.comp t₁ hL1).sub h1 using 1 <;> (try rfl) ; ring
  · convert (hF.hasDerivAt.comp t₂ hL2).sub h2 using 1 <;> (try rfl) ; ring

end
end MindFormal.ScalarExit
