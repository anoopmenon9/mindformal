import MindFormal.Tools.A630EncounterLaws.ScalarModes
import MindFormal.Tools.A630EncounterLaws.GaussianRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C : Type*} [Fintype C] [Nonempty C]

omit [Nonempty C] in
theorem basis_frame (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C)) (a d : C) :
    (∑ i,b i a*b i d)=if a=d then 1 else 0 := by
  simpa [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,eq_comm] using
    b.sum_inner_mul_inner (EuclideanSpace.basisFun C ℝ a)
    (EuclideanSpace.basisFun C ℝ d)

omit [Nonempty C] in
theorem readCov_diagonal (r s v : C → ℝ) :
    (∑ i,∑ j,r i*s j*diagonal v i j)=∑ i,r i*s i*v i := by
  simp [Matrix.diagonal,mul_ite]

theorem scalar_read_covariance (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C))
    (c₀ : C) (hb : b c₀=uniformVector) (α β : ℝ) (a d : C) :
    (∑ i,∑ j,b i a*b j d*diagonal (scalarRetention c₀ α β) i j)=
      β*(if a=d then 1 else 0)+(α-β)/(Fintype.card C:ℝ) := by
  rw [readCov_diagonal]
  have he (i : C) : scalarRetention c₀ α β i=β+if i=c₀ then α-β else 0 := by
    by_cases hi : i=c₀ <;> simp [scalarRetention,hi]
  simp_rw [he,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,basis_frame]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,hb,
    uniformVector_apply]
  have hd : (0:ℝ)<Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hoff : (1/Real.sqrt (Fintype.card C))*(1/Real.sqrt (Fintype.card C))*(α-β)=
      (α-β)/(Fintype.card C:ℝ) := by
    calc
      _ = (α-β)*(1/Real.sqrt (Fintype.card C))^2 := by ring
      _ = _ := by rw [div_pow,one_pow,Real.sq_sqrt hd.le]; ring
  rw [hoff]
  split_ifs <;> ring

omit [Fintype C] [Nonempty C] in
theorem scalar_retainedCov (c₀ : C) (plus minus blank : ℝ) :
    retainedCov (scalarRetention c₀ plus minus) (diagonal (fun _ ↦ blank))=
      diagonal (scalarRetention c₀ (blank/(1-plus^2)) (blank/(1-minus^2))) := by
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i=c₀ <;> simp [retainedCov,Matrix.diagonal,scalarRetention,hi,pow_two]
  · simp [retainedCov,Matrix.diagonal,hij]

theorem scalar_stationary_covariance (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C))
    (c₀ : C) (hb : b c₀=uniformVector) {plus minus blank : ℝ}
    (hp : 0 ≤ plus) (hp1 : plus<1) (hm : 0 ≤ minus) (hm1 : minus<1)
    (hblank : 0 ≤ blank) (m : EuclideanSpace ℝ C) (a d : C) :
    cov[modeRead (fun i ↦ b i a),modeRead (fun i ↦ b i d);
      multivariateGaussian m (retainedCov (scalarRetention c₀ plus minus)
        (diagonal (fun _ ↦ blank)))]=
      blank/(1-minus^2)*(if a=d then 1 else 0)+
        (blank/(1-plus^2)-blank/(1-minus^2))/(Fintype.card C:ℝ) := by
  have hρ (i : C) : 0 ≤ scalarRetention c₀ plus minus i := by
    unfold scalarRetention
    split_ifs <;> assumption
  have hρ1 (i : C) : scalarRetention c₀ plus minus i<1 := by
    unfold scalarRetention
    split_ifs <;> assumption
  have hQ : (diagonal (fun _ : C ↦ blank)).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun _ ↦ hblank)
  rw [modeRead_covariance _ _ _ (retainedCov_positive hρ hρ1 hQ),scalar_retainedCov]
  exact scalar_read_covariance b c₀ hb _ _ a d

omit [Nonempty C] in
theorem basis_read (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C))
    (x : EuclideanSpace ℝ C) (a : C) :
    modeRead (fun i ↦ b i a) x=b.repr.symm x a := by
  rw [← b.sum_repr_symm,modeRead_apply,euclidean_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.smul_apply,smul_eq_mul,mul_comm]

end
end MindFormal.A630EncounterLaws
