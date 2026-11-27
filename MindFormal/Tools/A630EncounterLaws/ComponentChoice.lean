import MindFormal.Tools.A630EncounterLaws.ComponentModes
import MindFormal.Tools.A630EncounterLaws.ScalarChoice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix A617Market
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

theorem linear_eq_modeRead {L : Type*} [Fintype L]
    (F : StrongDual ℝ (EuclideanSpace ℝ L)) :
    F=modeRead (fun l ↦ F (EuclideanSpace.basisFun L ℝ l)) := by
  ext x
  rw [modeRead_apply]
  nth_rw 1 [← (EuclideanSpace.basisFun L ℝ).sum_repr x]
  simp [map_sum,mul_comm]

namespace ComponentModes
variable {I : Type*} [Fintype I] {H C : I → Type*}
  [∀ i,Fintype (H i)] [∀ i,Fintype (C i)] [∀ i,Nonempty (C i)]

def coefficient (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (i : I) (a : C i) (l : Index H C) : ℝ :=
  read b w i a (EuclideanSpace.basisFun (Index H C) ℝ l)

omit [∀ i,Nonempty (C i)] in
theorem read_eq_modeRead
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (i : I) (a : C i) :
    read b w i a=modeRead (coefficient b w i a) := linear_eq_modeRead _

omit [∀ i,Nonempty (C i)] in
theorem projection_basis_self (i : I) (h k : H i) (c : C i) :
    projection i h (EuclideanSpace.basisFun (Index H C) ℝ ⟨i,(k,c)⟩)=
      if h=k then EuclideanSpace.basisFun (C i) ℝ c else 0 := by
  ext a
  by_cases hh : h=k
  · subst k
    simp [projection_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm]
  · simp [projection_apply,EuclideanSpace.basisFun_apply,hh]

omit [∀ i,Nonempty (C i)] in
theorem projection_basis_other (i j : I) (h : H i) (k : H j) (c : C j) (hij : i≠j) :
    projection i h (EuclideanSpace.basisFun (Index H C) ℝ ⟨j,(k,c)⟩)=0 := by
  ext a
  simp [projection_apply,EuclideanSpace.basisFun_apply,hij]

omit [∀ i,Nonempty (C i)] in
theorem coefficient_self
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (i : I) (a : C i) (h : H i) (c : C i) :
    coefficient b w i a ⟨i,(h,c)⟩=w i h*b i h c a := by
  unfold coefficient
  rw [read_apply]
  simp_rw [projection_basis_self]
  simp [apply_ite,EuclideanSpace.basisFun_apply,OrthonormalBasis.repr_symm_single,
    ite_apply]

omit [∀ i,Nonempty (C i)] in
theorem coefficient_other
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (i j : I) (a : C i) (h : H j) (c : C j) (hij : i≠j) :
    coefficient b w i a ⟨j,(h,c)⟩=0 := by
  unfold coefficient
  rw [read_apply]
  simp_rw [projection_basis_other i j _ h c hij]
  simp

def variance (P : ∀ i,H i → ScalarReference) (w : ∀ i,H i → ℝ) (i : I) : ℝ :=
  ∑ h,w i h^2*(P i h).blank^2/(1-(P i h).rhoMinus (C:=C i)^2)

def contrastVariance (P : ∀ i,H i → ScalarReference) (l : Index H C) : ℝ :=
  (P l.1 l.2.1).blank^2/(1-(P l.1 l.2.1).rhoMinus (C:=C l.1)^2)

omit [Fintype I] [∀ i,Fintype (H i)] in
theorem contrastVariance_positive (P : ∀ i,H i → ScalarReference) (l : Index H C) :
    0<contrastVariance (C:=C) P l := by
  apply div_pos (sq_pos_of_pos (P l.1 l.2.1).blank_positive)
  have hh := retention_square ((P l.1 l.2.1).retentions (C:=C l.1)).2.1.le
    ((P l.1 l.2.1).retentions (C:=C l.1)).2.2
  linarith [hh.2]

omit [∀ i,Nonempty (C i)] in
theorem coefficient_covariance
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (P : ∀ i,H i → ScalarReference) (i : I) (a d : C i) :
    (∑ l,∑ k,coefficient b w i a l*coefficient b w i d k*
      diagonal (contrastVariance (C:=C) P) l k)=
      if a=d then variance (C:=C) P w i else 0 := by
  have hd := readCov_diagonal (coefficient b w i a) (coefficient b w i d)
    (contrastVariance (C:=C) P)
  change _ = (if a=d then variance (C:=C) P w i else 0)
  calc
    _ = ∑ l,coefficient b w i a l*coefficient b w i d l*
        contrastVariance (C:=C) P l := by
      convert hd using 1
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      by_cases hlk : l=k <;> simp [Matrix.diagonal,hlk]
    _ = _ := ?_
  rw [Fintype.sum_sigma]
  have other (j : I) (hij : j≠i) :
      (∑ p : H j×C j,coefficient b w i a ⟨j,p⟩*
        coefficient b w i d ⟨j,p⟩*contrastVariance (C:=C) P ⟨j,p⟩)=0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [coefficient_other b w i j a p.1 p.2 (Ne.symm hij)]
    ring
  rw [Finset.sum_eq_single i (fun j _ hji ↦ other j hji) (by simp),Fintype.sum_prod_type]
  simp_rw [coefficient_self]
  change (∑ h,∑ c,(w i h*b i h c a)*(w i h*b i h c d)*
    ((P i h).blank^2/(1-(P i h).rhoMinus (C:=C i)^2)))=_
  simp_rw [show ∀ h c,(w i h*b i h c a)*(w i h*b i h c d)*
      ((P i h).blank^2/(1-(P i h).rhoMinus (C:=C i)^2))=
        (b i h c a*b i h c d)*
          (w i h^2*(P i h).blank^2/(1-(P i h).rhoMinus (C:=C i)^2)) by
    intros; ring]
  simp_rw [← Finset.sum_mul,basis_frame]
  by_cases had : a=d <;> simp [had,variance]

def commonMask (c₀ : ∀ i,C i) : Index H C → ℝ :=
  fun l ↦ if l.2.2=c₀ l.1 then 0 else 1

def blankCovariance (P : ∀ i,H i → ScalarReference) : Matrix (Index H C) (Index H C) ℝ :=
  diagonal (fun l ↦ (P l.1 l.2.1).blank^2)

omit [Fintype I] [∀ i,Fintype (H i)] [∀ i,Fintype (C i)] [∀ i,Nonempty (C i)] in
theorem blankCovariance_positive (P : ∀ i,H i → ScalarReference) :
    (blankCovariance (C:=C) P).PosSemidef :=
  posSemidef_diagonal_iff.mpr (fun l ↦ sq_nonneg (P l.1 l.2.1).blank)

omit [Fintype I] [∀ i,Fintype (H i)] [∀ i,Nonempty (C i)] in
theorem component_covariance_diagonal (P : ∀ i,H i → ScalarReference) (c₀ : ∀ i,C i) :
    retainedCov (retention P c₀) (blankCovariance P)=
      diagonal (fun l ↦ (P l.1 l.2.1).blank^2/(1-(retention P c₀ l)^2)) := by
  ext l k
  by_cases h : l=k
  · subst k
    simp [retainedCov,blankCovariance,Matrix.diagonal,pow_two]
  · simp [retainedCov,blankCovariance,Matrix.diagonal,h]

omit [∀ i,Nonempty (C i)] in
theorem erased_component_covariance (P : ∀ i,H i → ScalarReference) (c₀ : ∀ i,C i) :
    covarianceTerm (commonMask c₀) (retainedCov (retention P c₀) (blankCovariance P)) 1=
      covarianceTerm (commonMask c₀) (diagonal (contrastVariance (C:=C) P)) 1 := by
  rw [component_covariance_diagonal]
  ext l k
  by_cases h : l=k
  · subst k
    by_cases hc : l.2.2=c₀ l.1
    · simp [covarianceTerm_apply,commonMask,hc]
    · simp [covarianceTerm_apply,commonMask,hc,Matrix.diagonal,retention,
        ScalarReference.rho,scalarRetention,contrastVariance]
  · simp [covarianceTerm_apply,Matrix.diagonal,h]

theorem erased_component_law (P : ∀ i,H i → ScalarReference) (c₀ : ∀ i,C i)
    (m : EuclideanSpace ℝ (Index H C)) :
    (multivariateGaussian m (retainedCov (retention P c₀) (blankCovariance P))).map
      (modeScale (commonMask c₀))=
    (multivariateGaussian m (diagonal (contrastVariance (C:=C) P))).map
      (modeScale (commonMask c₀)) := by
  have hS := retainedCov_positive (retention_nonnegative P c₀) (retention_lt_one P c₀)
    (blankCovariance_positive (C:=C) P)
  have hT : (diagonal (contrastVariance (C:=C) P)).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun l ↦ (contrastVariance_positive P l).le)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_modeScale,charFun_modeScale,charFun_multivariateGaussian hS,
    charFun_multivariateGaussian hT,quadratic_modeScale,quadratic_modeScale,
    erased_component_covariance]

omit [Fintype I] [∀ i,Fintype (H i)] [∀ i,Fintype (C i)] [∀ i,Nonempty (C i)] in
theorem projection_erased (c₀ : ∀ i,C i) (i : I) (h : H i)
    (x : EuclideanSpace ℝ (Index H C)) :
    projection i h (modeScale (commonMask c₀) x)=eraseCommon (c₀ i) (projection i h x) := by
  ext a
  rfl

omit [Fintype I] in
theorem read_erased
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (c₀ : ∀ i,C i) (hb : ∀ i h,b i h (c₀ i)=uniformVector)
    (x : EuclideanSpace ℝ (Index H C)) (i : I) (a : C i) :
    read b w i a (modeScale (commonMask c₀) x)=read b w i a x-
      ∑ h,w i h*average ((b i h).repr.symm (projection i h x)).ofLp := by
  rw [read_apply,read_apply]
  simp_rw [projection_erased]
  have he (h : H i) := scalar_retention_physical (b i h) (c₀ i) (hb i h) 0 1
    ((b i h).repr.symm (projection i h x))
  simp only [LinearIsometryEquiv.apply_symm_apply,zero_smul,one_smul,zero_add] at he
  simp_rw [eraseCommon,he,PiLp.sub_apply,commonProject_apply,mul_sub]
  rw [Finset.sum_sub_distrib]

omit [Fintype I] in
theorem winner_erased [∀ i,LinearOrder (C i)]
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (c₀ : ∀ i,C i) (hb : ∀ i h,b i h (c₀ i)=uniformVector)
    (x : EuclideanSpace ℝ (Index H C)) (i : I) :
    Quantal.winner (fun a ↦ read b w i a (modeScale (commonMask c₀) x))=
      Quantal.winner (fun a ↦ read b w i a x) := by
  simp_rw [read_erased b w c₀ hb x i]
  exact Quantal.winner_offset _ _

end ComponentModes
end
end MindFormal.A630EncounterLaws
