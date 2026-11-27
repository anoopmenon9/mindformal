import MindFormal.Tools.A630EncounterLaws.GaussianRecursion

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {L Ω : Type*} [Fintype L] [MeasurableSpace Ω]

/-- The complete finite-start and stationary conclusion for the declared
affine Gaussian comparison. The stationary distribution is constructed;
neither invariance nor convergence is a premise of this proposition. -/
structure RetainedGaussian (ρ : L → ℝ) (m : EuclideanSpace ℝ L)
    (Q : Matrix L L ℝ) (Z : ℕ → Ω → EuclideanSpace ℝ L) (μ : Measure Ω) : Prop where
  zero : ∀ ω, modeProcess ρ m Z 0 ω=0
  step : ∀ n ω, modeProcess ρ m Z (n+1) ω=
    modeScale ρ (modeProcess ρ m Z n ω)+(m-modeScale ρ m)+Z n ω
  finite_law : ∀ n, HasLaw (modeProcess ρ m Z n)
    (multivariateGaussian (m-modeScale (fun i ↦ ρ i^n) m)
      (∑ k ∈ Finset.range n,covarianceTerm ρ Q k)) μ
  finite_covariance : ∀ n i j,
    (∑ k ∈ Finset.range n,covarianceTerm ρ Q k i j)=
      Q i j*(1-(ρ i*ρ j)^n)/(1-ρ i*ρ j)
  mean_limit : Tendsto (fun n ↦ m-modeScale (fun i ↦ ρ i^n) m) atTop (𝓝 m)
  covariance_limit : ∀ i j, Tendsto
    (fun n ↦ ∑ k ∈ Finset.range n,covarianceTerm ρ Q k i j)
    atTop (𝓝 (retainedCov ρ Q i j))
  positive : (retainedCov ρ Q).PosSemidef
  balance : retainedCov ρ Q=covarianceTerm ρ (retainedCov ρ Q) 1+Q
  summable : ∀ᵐ ω ∂μ, Summable (fun k ↦ modeScale (fun i ↦ ρ i^k) (Z k ω))
  series_law : HasLaw (fun ω ↦ ∑' k,modeScale (fun i ↦ ρ i^k) (Z k ω))
    (multivariateGaussian 0 (retainedCov ρ Q)) μ
  invariant : (multivariateGaussian m (retainedCov ρ Q)).map (modeScale ρ) ∗
    multivariateGaussian (m-modeScale ρ m) Q=multivariateGaussian m (retainedCov ρ Q)
  unique : ∀ ν : Measure (EuclideanSpace ℝ L), IsProbabilityMeasure ν →
    ν.map (modeScale ρ) ∗ multivariateGaussian (m-modeScale ρ m) Q=ν →
      ν=multivariateGaussian m (retainedCov ρ Q)
  coupling : ∀ x y : ℕ → EuclideanSpace ℝ L,
    (∀ n, x (n+1)-y (n+1)=modeScale ρ (x n-y n)) →
    (∀ n, x n-y n=modeScale (fun i ↦ ρ i^n) (x 0-y 0)) ∧
      Tendsto (fun n ↦ x n-y n) atTop (𝓝 0)

theorem retained_gaussian [IsProbabilityMeasure (μ : Measure Ω)]
    {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i<1)
    (m : EuclideanSpace ℝ L) {Q : Matrix L L ℝ} (hQ : Q.PosSemidef)
    (Z : ℕ → Ω → EuclideanSpace ℝ L)
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian 0 Q) μ)
    (independent : iIndepFun Z μ) : RetainedGaussian ρ m Q Z μ := by
  refine ⟨modeProcess_zero _ _ _,modeProcess_step _ _ _,
    modeProcess_law _ _ hQ _ hZ independent,?_,?_,?_,
    retainedCov_positive hρ hρ1 hQ,retainedCov_equation hρ hρ1 Q,
    gaussian_series_summable hρ hρ1 Z hZ,
    gaussian_series_law hρ hρ1 hQ Z hZ independent,
    gaussian_modes_invariant hρ hρ1 hQ m,?_,synchronous_modes hρ hρ1⟩
  · intro n i j
    simpa only [Matrix.sum_apply] using finite_covariance_formula hρ hρ1 Q n i j
  · simpa using tendsto_const_nhds.sub (modeScale_tendsto hρ hρ1 m)
  · exact fun i j ↦ (retainedCov_series hρ hρ1 Q i j).tendsto_sum_nat
  · intro ν hν invariant
    let := hν
    exact gaussian_modes_unique hρ hρ1 hQ m ν invariant

end
end MindFormal.A630EncounterLaws
