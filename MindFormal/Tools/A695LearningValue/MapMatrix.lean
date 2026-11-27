import MindFormal.Tools.A695LearningValue.LinearEvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set Filter NormedSpace
open scoped Topology Matrix BigOperators NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

def complexVector (x : I → ℝ) : I → ℂ := fun i ↦ x i

def complexOperator (A₀ : Matrix I I ℝ) : (I → ℂ) →L[ℂ] (I → ℂ) := by
  classical
  exact (Module.End.toContinuousLinearMap (I → ℂ))
    (Matrix.toLinAlgEquiv' (A₀.map Complex.ofReal))

theorem complexOperator_real (A₀ : Matrix I I ℝ) (x : I → ℝ) :
    complexOperator A₀ (complexVector x) = complexVector (A₀ *ᵥ x) := by
  classical
  ext i
  change (A₀.map Complex.ofReal *ᵥ complexVector x) i = ((A₀ *ᵥ x) i : ℂ)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, complexVector,
    Complex.ofReal_sum, Complex.ofReal_mul]

omit [Fintype I] [DecidableEq I] in
theorem complexVector_injective : Function.Injective (complexVector (I := I)) := by
  intro x y h
  funext i
  exact Complex.ofReal_injective (congrFun h i)

omit [Fintype I] [DecidableEq I] in
theorem complexVector_sub (x y : I → ℝ) :
    complexVector (x - y) = complexVector x - complexVector y := by
  ext i
  exact Complex.ofReal_sub _ _

theorem stable_real_det (A₀ : Matrix I I ℝ)
    (hs : ∀ ζ, Module.End.HasEigenvalue (complexOperator A₀).toLinearMap ζ → 0 < ζ.re) :
    A₀.det ≠ 0 := by
  classical
  have hu := stable_complex_unit (complexOperator A₀) hs
  have hl := hu.map (Module.End.toContinuousLinearMap (I → ℂ)).symm.toAlgHom
  have hm := hl.map (Matrix.toLinAlgEquiv' (R := ℂ) (n := I)).symm.toAlgHom
  have hm' : IsUnit (A₀.map Complex.ofReal) := by
    change IsUnit ((Matrix.toLinAlgEquiv' (R := ℂ) (n := I)).symm
      ((Module.End.toContinuousLinearMap (I → ℂ)).symm (complexOperator A₀))) at hm
    simpa only [complexOperator, AlgEquiv.symm_apply_apply] using hm
  have hn := ((A₀.map Complex.ofReal).isUnit_iff_isUnit_det.mp hm').ne_zero
  intro hz
  apply hn
  change (Complex.ofRealHom.mapMatrix A₀).det = 0
  rw [← Complex.ofRealHom.map_det A₀, hz]
  exact map_zero _

theorem cramer_endpoint (A₀ : Matrix I I ℝ) (b₀ : I → ℝ) (hd : A₀.det ≠ 0) :
    A₀ *ᵥ (A₀⁻¹ *ᵥ b₀) = b₀ ∧
    (∀ j, (A₀⁻¹ *ᵥ b₀) j = (A₀.updateCol j b₀).det / A₀.det) ∧
    (∀ w : I → ℝ, A₀⁻¹ *ᵥ b₀ = w ↔ A₀ *ᵥ w = b₀) := by
  classical
  have hu : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hd
  have he : A₀ *ᵥ (A₀⁻¹ *ᵥ b₀) = b₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A₀ hu, Matrix.one_mulVec]
  refine ⟨he, ?_, ?_⟩
  · intro j
    have hc := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A₀ b₀ hu) j
    change A₀.det * (A₀⁻¹ *ᵥ b₀) j = (A₀.updateCol j b₀).det at hc
    apply (eq_div_iff hd).mpr
    linarith
  · intro w
    constructor
    · intro hw
      rw [← hw]
      exact he
    · intro hw
      apply (Matrix.mulVec_injective_iff_isUnit.mpr (A₀.isUnit_iff_isUnit_det.mpr hu))
      exact he.trans hw.symm

/-- General stable real affine evolution, with the complex generalized
eigenspaces used only internally. Its endpoint is real and evaluated. -/
theorem stable_affine_endpoint (A₀ : Matrix I I ℝ) (b₀ : I → ℝ)
    (hs : ∀ ζ, Module.End.HasEigenvalue (complexOperator A₀).toLinearMap ζ → 0 < ζ.re)
    (x : ℝ → I → ℝ) (hc : ∀ H : ℝ≥0, ContinuousOn x (Icc 0 (H : ℝ)))
    (hd : ∀ H : ℝ≥0, ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt x (b₀ - A₀ *ᵥ x t) (Ici t) t) :
    let y := A₀⁻¹ *ᵥ b₀
    (∀ t : ℝ, 0 ≤ t → complexVector (x t) = complexVector y +
      exp ((-t : ℂ) • complexOperator A₀) (complexVector (x 0 - y))) ∧
    Tendsto x atTop (𝓝 y) ∧
    (∀ j, y j = (A₀.updateCol j b₀).det / A₀.det) ∧
    (∀ w : I → ℝ, y = w ↔ A₀ *ᵥ w = b₀) := by
  classical
  let y := A₀⁻¹ *ᵥ b₀
  obtain ⟨hy, hcr, hcal⟩ := cramer_endpoint A₀ b₀ (stable_real_det A₀ hs)
  have hT : complexOperator A₀ (complexVector y) = complexVector b₀ := by
    rw [complexOperator_real, hy]
  have hsol (t : ℝ) (ht : 0 ≤ t) : complexVector (x t) = complexVector y +
      exp ((-t : ℂ) • complexOperator A₀) (complexVector (x 0 - y)) := by
    have hxc : ContinuousOn (fun s ↦ complexVector (x s)) (Icc 0 t) := by
      apply continuousOn_pi.mpr
      intro j
      exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_pi.mp (by simpa only [Real.coe_toNNReal _ ht] using hc t.toNNReal)) j)
    have hxd : ∀ s ∈ Ico (0 : ℝ) t,
        HasDerivWithinAt (fun s ↦ complexVector (x s))
          (complexVector b₀ - complexOperator A₀ (complexVector (x s))) (Ici s) s := by
      intro s hs'
      apply hasDerivWithinAt_pi.mpr
      intro j
      have hh := (hasDerivWithinAt_pi.mp
        (hd t.toNNReal s (by simpa only [Real.coe_toNNReal _ ht] using hs'))) j
      simpa only [complexVector, complexOperator_real, Pi.sub_apply, Complex.ofReal_sub] using
        hh.ofReal_comp
    have hh := affine_evolution_unique (complexOperator A₀) (complexVector b₀)
      (complexVector y) hT t ht (fun s ↦ complexVector (x s)) hxc hxd
    simpa only [complexVector_sub] using hh
  refine ⟨hsol, ?_, hcr, hcal⟩
  have hdec := stable_complex_decay (complexOperator A₀) hs (complexVector (x 0 - y))
  have hlim : Tendsto (fun t ↦ complexVector (x t)) atTop (𝓝 (complexVector y)) := by
    have hh := (tendsto_const_nhds (x := complexVector y)).add hdec
    rw [add_zero] at hh
    apply hh.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hsol t ht).symm
  apply tendsto_pi_nhds.mpr
  intro j
  have hh := (Complex.continuous_re.tendsto _).comp ((tendsto_pi_nhds.mp hlim) j)
  simpa only [complexVector, Function.comp_def, Complex.ofReal_re] using hh

end
end MindFormal.A695LearningValue
