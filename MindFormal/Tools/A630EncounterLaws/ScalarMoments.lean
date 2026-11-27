import MindFormal.Tools.A630EncounterLaws.ScalarReference
import MindFormal.Tools.A630EncounterLaws.RetainedGaussian

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C : Type*} [Fintype C] [Nonempty C]

omit [Fintype C] [Nonempty C] in
theorem scalarRetention_pow (c₀ : C) (p q : ℝ) (n : ℕ) :
    (fun i ↦ scalarRetention c₀ p q i^n)=scalarRetention c₀ (p^n) (q^n) := by
  funext i
  unfold scalarRetention
  split_ifs <;> rfl

theorem scalar_finite_covariance (P : ScalarReference) (c₀ : C) (n : ℕ) :
    (∑ k ∈ Finset.range n,covarianceTerm (P.rho c₀) P.Q k)=
      diagonal (scalarRetention c₀
        (P.blank^2*(1-(P.rhoPlus (C:=C)^2)^n)/(1-P.rhoPlus (C:=C)^2))
        (P.blank^2*(1-(P.rhoMinus (C:=C)^2)^n)/(1-P.rhoMinus (C:=C)^2))) := by
  ext i j
  rw [finite_covariance_formula (P.rho_nonnegative c₀) (P.rho_lt_one c₀)]
  by_cases hij : i=j
  · subst j
    by_cases hi : i=c₀ <;>
      simp [ScalarReference.Q,Matrix.diagonal,ScalarReference.rho,scalarRetention,hi,pow_two]
  · simp [ScalarReference.Q,Matrix.diagonal,hij]

theorem scalar_physical_mean (P : ScalarReference) (c₀ : C)
    (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C)) (hb : b c₀=uniformVector)
    (U : C → ℝ) (n : ℕ) (a : C) (S : Matrix C C ℝ) :
    (∫ x,modeRead (fun i ↦ b i a) x ∂multivariateGaussian
      (b.repr (P.target U)-modeScale (fun i ↦ P.rho c₀ i^n) (b.repr (P.target U))) S)=
    P.target U a-(P.rhoPlus (C:=C)^n*average (P.target U).ofLp+
      P.rhoMinus (C:=C)^n*(P.target U a-average (P.target U).ofLp)) := by
  rw [modeRead_mean,← modeRead_apply,basis_read,map_sub,b.repr.symm_apply_apply]
  rw [show (fun i ↦ P.rho c₀ i^n)=scalarRetention c₀
      (P.rhoPlus (C:=C)^n) (P.rhoMinus (C:=C)^n) from scalarRetention_pow _ _ _ _]
  rw [scalar_retention_physical b c₀ hb]
  simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,commonProject_apply]

end
end MindFormal.A630EncounterLaws
