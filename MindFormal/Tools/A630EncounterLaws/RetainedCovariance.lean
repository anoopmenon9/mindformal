import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {L : Type*} [Fintype L]

def retainedCov (ρ : L → ℝ) (Q : Matrix L L ℝ) : Matrix L L ℝ :=
  fun i j ↦ Q i j/(1-ρ i*ρ j)

def covarianceTerm (ρ : L → ℝ) (Q : Matrix L L ℝ) (k : ℕ) : Matrix L L ℝ :=
  diagonal (fun i ↦ ρ i^k)*Q*(diagonal (fun i ↦ ρ i^k))ᴴ

theorem covarianceTerm_apply (ρ : L → ℝ) (Q : Matrix L L ℝ) (k : ℕ) (i j : L) :
    covarianceTerm ρ Q k i j=(ρ i*ρ j)^k*Q i j := by
  simp only [covarianceTerm,diagonal_conjTranspose,star_trivial,
    diagonal_mul,mul_diagonal,mul_pow]
  ring

omit [Fintype L] in
theorem retention_product {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) (i j : L) : 0 ≤ ρ i*ρ j ∧ ρ i*ρ j<1 := by
  refine ⟨mul_nonneg (hρ i) (hρ j),?_⟩
  nlinarith [mul_nonneg (hρ i) (sub_nonneg.mpr (hρ1 j).le),hρ1 i]

/-- The covariance is the actual convergent matrix geometric series,
including off-diagonal innovation correlations between any modes. -/
theorem retainedCov_series {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) (Q : Matrix L L ℝ) (i j : L) :
    HasSum (fun k ↦ covarianceTerm ρ Q k i j) (retainedCov ρ Q i j) := by
  have hr := retention_product hρ hρ1 i j
  have hh := (hasSum_geometric_of_lt_one hr.1 hr.2).mul_right (Q i j)
  simpa only [covarianceTerm_apply,retainedCov,div_eq_mul_inv,mul_comm] using hh

omit [Fintype L] in
variable [Finite L] in
theorem retainedCov_positive {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) {Q : Matrix L L ℝ} (hQ : Q.PosSemidef) :
    (retainedCov ρ Q).PosSemidef := by
  let : Fintype L := Fintype.ofFinite L
  have hs (k : ℕ) : (covarianceTerm ρ Q k).PosSemidef :=
    hQ.mul_mul_conjTranspose_same _
  have hp (n : ℕ) : (∑ k ∈ Finset.range n,covarianceTerm ρ Q k).PosSemidef :=
    posSemidef_sum _ (fun k _ ↦ hs k)
  have ht : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,covarianceTerm ρ Q k) atTop
      (𝓝 (retainedCov ρ Q)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [Matrix.sum_apply] using (retainedCov_series hρ hρ1 Q i j).tendsto_sum_nat
  exact Matrix.posSemidef_is_closed.mem_of_tendsto ht (.of_forall hp)

theorem retainedCov_equation {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) (Q : Matrix L L ℝ) :
    retainedCov ρ Q=covarianceTerm ρ (retainedCov ρ Q) 1+Q := by
  ext i j
  rw [Matrix.add_apply,covarianceTerm_apply,pow_one]
  dsimp [retainedCov]
  have hn : 1-ρ i*ρ j ≠ 0 := by linarith [(retention_product hρ hρ1 i j).2]
  field_simp
  ring

theorem retainedCov_unique {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) (Q S : Matrix L L ℝ)
    (equation : S=covarianceTerm ρ S 1+Q) : S=retainedCov ρ Q := by
  ext i j
  have he := congrFun (congrFun equation i) j
  rw [Matrix.add_apply,covarianceTerm_apply,pow_one] at he
  dsimp [retainedCov]
  apply (eq_div_iff (by linarith [(retention_product hρ hρ1 i j).2] : 1-ρ i*ρ j ≠ 0)).mpr
  nlinarith

theorem finite_covariance_formula {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) (Q : Matrix L L ℝ) (n : ℕ) (i j : L) :
    (∑ k ∈ Finset.range n,covarianceTerm ρ Q k) i j=
      Q i j*(1-(ρ i*ρ j)^n)/(1-ρ i*ρ j) := by
  simp_rw [Matrix.sum_apply,covarianceTerm_apply]
  rw [← Finset.sum_mul,geom_sum_eq (ne_of_lt (retention_product hρ hρ1 i j).2)]
  have hn : 1-ρ i*ρ j ≠ 0 := by linarith [(retention_product hρ hρ1 i j).2]
  have hn' : ρ i*ρ j-1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt (retention_product hρ hρ1 i j).2)
  field_simp [hn,hn']
  ring

/-- This constructs the joint Gaussian, even for a singular blank
covariance, and proves every covariance entry of that distribution. -/
theorem retained_gaussian_covariance {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) {Q : Matrix L L ℝ} (hQ : Q.PosSemidef)
    (m : EuclideanSpace ℝ L) (i j : L) :
    cov[fun x ↦ x i,fun x ↦ x j;multivariateGaussian m (retainedCov ρ Q)]=
      Q i j/(1-ρ i*ρ j) :=
  covariance_eval_multivariateGaussian (retainedCov_positive hρ hρ1 hQ) i j

end
end MindFormal.A630EncounterLaws
