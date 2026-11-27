import MindFormal.Tools.A672Repairs.RadialAlgebra

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set Filter ItoFiltration
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq

variable {Ω D J : Type*} [mΩ : MeasurableSpace Ω] [Fintype D] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Bounded radial Itô on genuine original rows. The finite variation is
identified with the actual drift primitive, and covariance uses every
original source product. This is a path identity, not an expectation hold. -/
theorem radial_ito_path (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : D → OriginalRow ℱ μ H J)
    (X : ℝ≥0 → Ω → D → ℝ) (c : Ω → D → ℝ) (A : D → ℝ≥0 → Ω → ℝ)
    (d : ℝ≥0 → Ω → D → ℝ) (σ : ℝ≥0 → Ω → D → J → ℝ)
    (loss force : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ,∀ t k,X t ω k=c ω k+A k t ω+rowCont hB H (f k) t ω)
    (hc : Measurable c) (hA : ∀ k t,Measurable (A k t))
    (hAc : ∀ k,∀ᵐ ω ∂μ,ContinuousOn (fun t ↦ A k t ω) (Icc 0 H))
    (hAv : ∀ k,∀ᵐ ω ∂μ,BoundedVariationOn (fun t ↦ A k t ω) (Icc 0 H))
    (hp : IsStronglyPredictable ℱ X) (hXc : ∀ᵐ ω ∂μ,Continuous fun t ↦ X t ω)
    (hd : ∀ᵐ ω ∂μ,∀ k,IntegrableOn (fun t ↦ d t ω k) (Ioc 0 H) timeMeasure)
    (hAd : ∀ᵐ ω ∂μ,∀ t ∈ Icc 0 H,∀ k,A k t ω=timePrimitive H (fun s ↦ d s ω k) t)
    (hn : ∀ᵐ ω ∂μ,∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),∀ k j,f k j (t,ω)=σ t ω k j)
    (hdot : ∀ t ∈ Ioc 0 H,∀ ω,(∑ k,X t ω k*d t ω k)=-loss t ω+force t ω)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂μ,radial R (X H ω)-radial R (X 0 ω)=
      (∫ t in Ioc 0 H,radialGenerator R (energy (X t ω)) (loss t ω) (force t ω)
        (frobenius (σ t ω)) (radialCross (X t ω) (σ t ω)) ∂timeMeasure)+
      finiteStochasticTerm hB H (radial_smooth R) hp
        (fun k t ω ↦ radial_gradient_bound hR (X t ω) k) f ω := by
  let C := fun k t ω ↦ radial_gradient_bound hR (X t ω) k
  have hi := finiteRowIto_boundedGradient hB (radial_smooth R) H f c A X hX hc hA hAc hAv hp hXc C
  have hcov (k l : D) := (integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowCovDensity_integrable (f k) (f l))).prod_left_ae
  filter_upwards [hi,hXc,hd,hAd,hn,ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hcov k)]
    with ω hi hx hd ha hn hcov
  have hdi (k : D) : IntegrableOn (fun t ↦ stateFirst (radial R) (X t ω) k*d t ω k)
      (Ioc 0 H) timeMeasure := integrableOn_continuous_mul (hd k)
        (((stateFirst_continuous (radial_smooth R) k).comp hx).continuousOn)
  have hqi (k l : D) : IntegrableOn (fun t ↦ stateSecond (radial R) (X t ω) k l*
      rowCovDensity (f k) (f l) (t,ω)) (Ioc 0 H) timeMeasure :=
    integrableOn_continuous_mul (hcov k l)
      (((stateSecond_continuous (radial_smooth R) k l).comp hx).continuousOn)
  have hs : finiteStieltjes (radial R) (fun t ↦ X t ω) (fun t k ↦ A k t ω) H =
      ∫ t in Ioc 0 H,∑ k,stateFirst (radial R) (X t ω) k*d t ω k ∂timeMeasure := by
    unfold finiteStieltjes
    rw [integral_finsetSum Finset.univ (fun k _ ↦ hdi k)]
    apply Finset.sum_congr rfl
    intro k _
    rw [StieltjesParts.localIntegral_congr H _ (fun t ht ↦ ha t ht k)]
    exact localIntegral_timePrimitive H _ _ (hd k)
      (((stateFirst_continuous (radial_smooth R) k).comp hx).continuousOn)
  have hq : (1/2:ℝ)*finiteCovarianceTerm (radial R) H f X ω =
      ∫ t in Ioc 0 H,(1/2:ℝ)*(∑ k,∑ l,stateSecond (radial R) (X t ω) k l*
        rowCovDensity (f k) (f l) (t,ω)) ∂timeMeasure := by
    rw [integral_const_mul]
    unfold finiteCovarianceTerm
    congr 1
    rw [integral_finsetSum _ (fun k _ ↦ integrable_finsetSum Finset.univ (fun l _ ↦ hqi k l))]
    apply Finset.sum_congr rfl
    intro k _
    exact (integral_finsetSum _ (fun l _ ↦ hqi k l)).symm
  have hsum := integral_add (integrable_finsetSum Finset.univ (fun k _ ↦ hdi k))
    ((integrable_finsetSum Finset.univ (fun k _ ↦ integrable_finsetSum Finset.univ (fun l _ ↦ hqi k l))).const_mul (1/2:ℝ))
  have he : (∫ t in Ioc 0 H,radialGenerator R (energy (X t ω)) (loss t ω) (force t ω)
        (frobenius (σ t ω)) (radialCross (X t ω) (σ t ω)) ∂timeMeasure)=
      (∫ t in Ioc 0 H,∑ k,stateFirst (radial R) (X t ω) k*d t ω k ∂timeMeasure)+
      (∫ t in Ioc 0 H,(1/2:ℝ)*(∑ k,∑ l,stateSecond (radial R) (X t ω) k l*
        rowCovDensity (f k) (f l) (t,ω)) ∂timeMeasure) := by
    rw [← hsum]
    apply integral_congr_ae
    filter_upwards [hn,ae_restrict_mem measurableSet_Ioc] with t hn ht
    simp only [rowCovDensity,tsum_fintype,hn]
    rw [radial_drift hR _ _ _ _ (hdot t ht ω),radial_covariance hR]
    unfold radialGenerator
    ring
  rw [hs] at hi
  rw [hq] at hi
  linarith only [hi,he]

end
end MindFormal.A672Repairs
