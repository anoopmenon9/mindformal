import MindFormal.Tools.A630EncounterLaws.GaussianRecursion
import MindFormal.Tools.A630EncounterLaws.Acquisition

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C : Type*} [Fintype C] [Nonempty C]

def uniformVector : EuclideanSpace ℝ C :=
  WithLp.toLp 2 (fun _ ↦ 1/Real.sqrt (Fintype.card C))

omit [Nonempty C] in
@[simp] theorem uniformVector_apply (a : C) :
    (uniformVector : EuclideanSpace ℝ C) a=1/Real.sqrt (Fintype.card C) := rfl

theorem uniformVector_norm : ‖(uniformVector : EuclideanSpace ℝ C)‖=1 := by
  have hd : (0:ℝ)<Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hh : ‖(uniformVector : EuclideanSpace ℝ C)‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [uniformVector_apply,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,div_pow,one_pow]
    rw [Real.sq_sqrt hd.le]
    simp [hd.ne']
  nlinarith [norm_nonneg (uniformVector : EuclideanSpace ℝ C)]

/-- The common/contrast coordinates exist on every nonempty finite menu;
no binary restriction or externally supplied diagonalization is needed. -/
theorem scalar_basis_exists (c₀ : C) :
    ∃ b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C), b c₀=uniformVector := by
  have hv : Orthonormal ℝ (({c₀}:Set C).domRestrict
      (fun _ : C ↦ (uniformVector : EuclideanSpace ℝ C))) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i=j := Subsingleton.elim _ _
    subst j
    simp only [Set.domRestrict_apply,↓reduceIte]
    simp only [real_inner_self_eq_norm_sq,uniformVector_norm,one_pow]
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp only [finrank_euclideanSpace])
  exact ⟨b,hb c₀ (by simp)⟩

def commonProject (x : EuclideanSpace ℝ C) : EuclideanSpace ℝ C :=
  WithLp.toLp 2 (fun _ ↦ average x.ofLp)

omit [Nonempty C] in
@[simp] theorem commonProject_apply (x : EuclideanSpace ℝ C) (a : C) :
    commonProject x a=average x.ofLp := rfl

theorem common_projection (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C)) (c₀ : C)
    (hb : b c₀=uniformVector) (x : EuclideanSpace ℝ C) :
    (b.repr x c₀) • b c₀=commonProject x := by
  have hd : (0:ℝ)<Fintype.card C := by exact_mod_cast Fintype.card_pos
  ext a
  rw [PiLp.smul_apply,b.repr_apply_apply,hb]
  simp only [uniformVector_apply,PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial,smul_eq_mul,commonProject_apply,average]
  rw [← Finset.sum_mul]
  calc
    _ = (∑ i,x i)*((1/Real.sqrt (Fintype.card C))^2) := by ring
    _ = _ := by rw [div_pow,one_pow,Real.sq_sqrt hd.le]; ring

def scalarRetention (c₀ : C) (plus minus : ℝ) : C → ℝ :=
  fun c ↦ if c=c₀ then plus else minus

omit [Fintype C] [Nonempty C] in
theorem scalar_mode_split (c₀ : C) (plus minus : ℝ) (y : EuclideanSpace ℝ C) :
    modeScale (scalarRetention c₀ plus minus) y=
      minus • y+(plus-minus) • EuclideanSpace.single c₀ (y c₀) := by
  ext i
  by_cases hi : i=c₀
  · subst i
    simp only [modeScale_apply,scalarRetention,↓reduceIte,PiLp.add_apply,PiLp.smul_apply,
      PiLp.single_apply,smul_eq_mul,↓reduceIte]
    ring
  · simp [modeScale_apply,scalarRetention,hi]

theorem scalar_retention_physical (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C))
    (c₀ : C) (hb : b c₀=uniformVector) (plus minus : ℝ) (x : EuclideanSpace ℝ C) :
    b.repr.symm (modeScale (scalarRetention c₀ plus minus) (b.repr x))=
      plus • commonProject x+minus • (x-commonProject x) := by
  have hh : b.repr.symm (EuclideanSpace.single c₀ (b.repr x c₀))=
      (b.repr x c₀) • b c₀ := by
    apply b.repr.injective
    simp only [LinearIsometryEquiv.apply_symm_apply,map_smul,b.repr_self]
    ext i
    by_cases hi : c₀=i <;> simp [hi]
  rw [scalar_mode_split,map_add,map_smul,map_smul,LinearIsometryEquiv.symm_apply_apply,
    hh,common_projection b c₀ hb]
  module

end
end MindFormal.A630EncounterLaws
