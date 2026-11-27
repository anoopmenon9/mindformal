import MindFormal.Tools.A630EncounterLaws.RetainedCovariance
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {L : Type*} [Fintype L]

def modeScale (ρ : L → ℝ) : EuclideanSpace ℝ L →L[ℝ] EuclideanSpace ℝ L :=
  (EuclideanSpace.equiv L ℝ).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi (fun i ↦ ρ i • ContinuousLinearMap.proj i)) ∘L
    (EuclideanSpace.equiv L ℝ).toContinuousLinearMap

omit [Fintype L] in
@[simp] theorem modeScale_apply (ρ : L → ℝ) (x : EuclideanSpace ℝ L) (i : L) :
    modeScale ρ x i=ρ i*x i := rfl

theorem modeScale_inner (ρ : L → ℝ) (x y : EuclideanSpace ℝ L) :
    ⟪modeScale ρ x,y⟫=⟪x,modeScale ρ y⟫ := by
  simp only [PiLp.inner_apply,modeScale_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪ρ i • x i,y i⟫=⟪x i,ρ i • y i⟫
  simp only [real_inner_smul_left,inner_smul_right]

omit [Fintype L] in
theorem modeScale_comp (ρ : L → ℝ) (n : ℕ) (x : EuclideanSpace ℝ L) :
    modeScale ρ (modeScale (fun i ↦ ρ i^n) x)=modeScale (fun i ↦ ρ i^(n+1)) x := by
  ext i
  simp only [modeScale_apply,pow_succ]
  ring

omit [Fintype L] in
theorem modeScale_tendsto {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) (x : EuclideanSpace ℝ L) :
    Tendsto (fun n ↦ modeScale (fun i ↦ ρ i^n) x) atTop (𝓝 0) := by
  apply (EuclideanSpace.equiv L ℝ).symm.continuous.tendsto 0 |>.comp
  apply tendsto_pi_nhds.mpr
  intro i
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hρ i) (hρ1 i)).mul_const (x i)

theorem charFun_modeScale (ν : Measure (EuclideanSpace ℝ L)) (ρ : L → ℝ)
    (t : EuclideanSpace ℝ L) :
    charFun (ν.map (modeScale ρ)) t=charFun ν (modeScale ρ t) := by
  rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  rw [modeScale_inner]

theorem quadratic_modeScale (ρ : L → ℝ) (S : Matrix L L ℝ)
    (t : EuclideanSpace ℝ L) :
    modeScale ρ t ⬝ᵥ S *ᵥ modeScale ρ t=
      t ⬝ᵥ covarianceTerm ρ S 1 *ᵥ t := by
  simp only [dotProduct,mulVec,modeScale_apply,covarianceTerm_apply,pow_one,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual affine transition of the declared joint Gaussian modes.
Off-diagonal blank covariances, singular covariances, and unequal rates
are all retained. No invariant law is an input to this construction. -/
theorem gaussian_modes_invariant {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) {Q : Matrix L L ℝ} (hQ : Q.PosSemidef)
    (m : EuclideanSpace ℝ L) :
    (multivariateGaussian m (retainedCov ρ Q)).map (modeScale ρ) ∗
      multivariateGaussian (m-modeScale ρ m) Q=
        multivariateGaussian m (retainedCov ρ Q) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv,charFun_modeScale,
    charFun_multivariateGaussian (retainedCov_positive hρ hρ1 hQ),
    charFun_multivariateGaussian hQ,
    charFun_multivariateGaussian (retainedCov_positive hρ hρ1 hQ),← Complex.exp_add]
  have hi : ⟪modeScale ρ t,m⟫+⟪t,m-modeScale ρ m⟫=⟪t,m⟫ := by
    rw [modeScale_inner,inner_sub_right]
    ring
  have hv : modeScale ρ t ⬝ᵥ retainedCov ρ Q *ᵥ modeScale ρ t+
      t ⬝ᵥ Q *ᵥ t=t ⬝ᵥ retainedCov ρ Q *ᵥ t := by
    rw [quadratic_modeScale,← dotProduct_add,← add_mulVec,
      ← retainedCov_equation hρ hρ1]
  congr 1
  have hi' := congrArg (fun x : ℝ ↦ (x:ℂ)*Complex.I) hi
  have hv' := congrArg (fun x : ℝ ↦ (x:ℂ)/2) hv
  push_cast at hi' hv'
  linear_combination hi' - hv'

/-- Uniqueness among all probability distributions, without moments on
the competing invariant law. The quotient of characteristic functions is
unchanged by the contracting transpose map, and continuity at zero fixes
that quotient to one. -/
theorem gaussian_modes_unique {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) {Q : Matrix L L ℝ} (hQ : Q.PosSemidef)
    (m : EuclideanSpace ℝ L) (ν : Measure (EuclideanSpace ℝ L))
    [IsProbabilityMeasure ν]
    (invariant : ν.map (modeScale ρ) ∗ multivariateGaussian (m-modeScale ρ m) Q=ν) :
    ν=multivariateGaussian m (retainedCov ρ Q) := by
  let γ := multivariateGaussian m (retainedCov ρ Q)
  let innovation := multivariateGaussian (m-modeScale ρ m) Q
  have hγ := gaussian_modes_invariant hρ hρ1 hQ m
  have nonzero (t : EuclideanSpace ℝ L) : charFun γ t ≠ 0 := by
    rw [charFun_multivariateGaussian (retainedCov_positive hρ hρ1 hQ)]
    exact Complex.exp_ne_zero _
  have factor (t : EuclideanSpace ℝ L) :
      charFun γ t=charFun γ (modeScale ρ t)*charFun innovation t := by
    change charFun (multivariateGaussian m (retainedCov ρ Q)) t=_
    conv_lhs => rw [← hγ]
    rw [charFun_conv,charFun_modeScale]
  have factor' (t : EuclideanSpace ℝ L) :
      charFun ν t=charFun ν (modeScale ρ t)*charFun innovation t := by
    conv_lhs => rw [← invariant]
    rw [charFun_conv,charFun_modeScale]
  let R := fun t ↦ charFun ν t/charFun γ t
  have step (t : EuclideanSpace ℝ L) : R t=R (modeScale ρ t) := by
    dsimp [R]
    rw [factor t,factor' t,mul_div_mul_right]
    rw [charFun_multivariateGaussian hQ]
    exact Complex.exp_ne_zero _
  have iterate (t : EuclideanSpace ℝ L) (n : ℕ) :
      R (modeScale (fun i ↦ ρ i^n) t)=R t := by
    induction n with
    | zero =>
      have hh : modeScale (fun i ↦ ρ i^0) t=t := by ext i; simp
      rw [hh]
    | succ n ih => rw [← modeScale_comp,← step,ih]
  have hc : Continuous R := continuous_charFun.div continuous_charFun nonzero
  apply Measure.ext_of_charFun
  funext t
  have ht := hc.continuousAt.tendsto.comp (modeScale_tendsto hρ hρ1 t)
  have hn : Tendsto (fun n ↦ R (modeScale (fun i ↦ ρ i^n) t)) atTop (𝓝 (R t)) := by
    simpa only [iterate] using tendsto_const_nhds (x:=R t)
  have he : R t=1 := by
    rw [← tendsto_nhds_unique ht hn]
    simp [R]
  exact (div_eq_one_iff_eq (nonzero t)).mp he

end
end MindFormal.A630EncounterLaws
