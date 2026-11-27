import MindFormal.Tools.A630EncounterLaws.ScalarMoments

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

namespace ComponentModes
variable {I : Type*} [Fintype I] {H C : I → Type*}
  [∀ i, Fintype (H i)] [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

abbrev Index (H C : I → Type*) := Σ i, H i × C i

def projection (i : I) (h : H i) :
    EuclideanSpace ℝ (Index H C) →L[ℝ] EuclideanSpace ℝ (C i) :=
  (EuclideanSpace.equiv (C i) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun a ↦ EuclideanSpace.proj (⟨i,(h,a)⟩ : Index H C))

omit [Fintype I] [∀ i, Fintype (H i)] [∀ i, Fintype (C i)]
  [∀ i, Nonempty (C i)] in
@[simp] theorem projection_apply (i : I) (h : H i)
    (x : EuclideanSpace ℝ (Index H C)) (a : C i) : projection i h x a=x ⟨i,(h,a)⟩ := rfl

def target (P : ∀ i, H i → ScalarReference)
    (b : ∀ i, H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (U : ∀ i, H i → C i → ℝ) : EuclideanSpace ℝ (Index H C) :=
  WithLp.toLp 2 (fun l ↦ (b l.1 l.2.1).repr ((P l.1 l.2.1).target (U l.1 l.2.1)) l.2.2)

omit [Fintype I] [∀ i, Fintype (H i)] [∀ i, Nonempty (C i)] in
theorem projection_target (P : ∀ i, H i → ScalarReference)
    (b : ∀ i, H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (U : ∀ i, H i → C i → ℝ) (i : I) (h : H i) :
    projection i h (target P b U)=(b i h).repr ((P i h).target (U i h)) := by
  ext a
  rfl

def retention (P : ∀ i, H i → ScalarReference) (c₀ : ∀ i, C i) : Index H C → ℝ :=
  fun l ↦ (P l.1 l.2.1).rho (c₀ l.1) l.2.2

omit [Fintype I] [∀ i, Fintype (H i)] in
theorem retention_nonnegative (P : ∀ i, H i → ScalarReference) (c₀ : ∀ i, C i)
    (l : Index H C) : 0 ≤ retention P c₀ l := (P l.1 l.2.1).rho_nonnegative _ _

omit [Fintype I] [∀ i, Fintype (H i)] in
theorem retention_lt_one (P : ∀ i, H i → ScalarReference) (c₀ : ∀ i, C i)
    (l : Index H C) : retention P c₀ l<1 := (P l.1 l.2.1).rho_lt_one _ _

set_option synthInstance.maxHeartbeats 200000 in
-- The dependent block projection needs additional instance synthesis work.
def read (b : ∀ i, H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i, H i → ℝ) (i : I) (a : C i) :
    StrongDual ℝ (EuclideanSpace ℝ (Index H C)) :=
  ∑ h, w i h • (EuclideanSpace.proj a).comp
    ((b i h).repr.symm.toContinuousLinearMap.comp (projection i h))

omit [Fintype I] [∀ i, Nonempty (C i)] in
theorem read_apply (b : ∀ i, H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i, H i → ℝ) (i : I) (a : C i)
    (x : EuclideanSpace ℝ (Index H C)) :
    read b w i a x=∑ h,w i h*((b i h).repr.symm (projection i h x)) a := by
  simp [read]

def mean (P : ∀ i, H i → ScalarReference) (w : ∀ i, H i → ℝ)
    (U : ∀ i, H i → C i → ℝ) (i : I) (a : C i) : ℝ :=
  ∑ h,w i h*(P i h).gain*U i h a

def offset (P : ∀ i, H i → ScalarReference) (w : ∀ i, H i → ℝ)
    (U : ∀ i, H i → C i → ℝ) (i : I) : ℝ :=
  ∑ h,w i h*((P i h).horizon/(P i h).cue-(P i h).gain)*average (U i h)

omit [Fintype I] [∀ i, Nonempty (C i)] in
theorem read_target (P : ∀ i, H i → ScalarReference)
    (b : ∀ i, H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i, H i → ℝ) (U : ∀ i, H i → C i → ℝ) (i : I) (a : C i) :
    read b w i a (target P b U)=mean P w U i a+offset P w U i := by
  rw [read_apply]
  simp_rw [projection_target,LinearIsometryEquiv.symm_apply_apply]
  unfold mean offset
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  change w i h*acquisitionTarget _ _ _ _ _ (U i h) a=_
  unfold acquisitionTarget ScalarReference.gain acquisitionGain
  ring

omit [∀ i, Nonempty (C i)] in
theorem read_mean (P : ∀ i, H i → ScalarReference)
    (b : ∀ i, H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i, H i → ℝ) (U : ∀ i, H i → C i → ℝ)
    (S : Matrix (Index H C) (Index H C) ℝ) (i : I) (a : C i) :
    (∫ x,read b w i a x ∂multivariateGaussian (target P b U) S)=
      mean P w U i a+offset P w U i := by
  rw [(read b w i a).integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian,read_target]

omit [∀ i, Nonempty (C i)] in
/-- The joint score read is linear, including negative cost coefficients.
It preserves joint Gaussianity across players with different menus. -/
theorem joint_gaussian (P : ∀ i, H i → ScalarReference)
    (b : ∀ i, H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i, H i → ℝ) (U : ∀ i, H i → C i → ℝ)
    (S : Matrix (Index H C) (Index H C) ℝ) :
    HasGaussianLaw (fun x (a : Σ i,C i) ↦ read b w a.1 a.2 x)
      (multivariateGaussian (target P b U) S) := by
  let R : EuclideanSpace ℝ (Index H C) →L[ℝ] ((a : Σ i,C i) → ℝ) :=
    ContinuousLinearMap.pi (fun a ↦ read b w a.1 a.2)
  exact IsGaussian.hasGaussianLaw_id.map_fun R

end ComponentModes
end
end MindFormal.A630EncounterLaws
