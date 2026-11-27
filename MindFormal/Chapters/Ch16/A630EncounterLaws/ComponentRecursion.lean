import MindTag
import MindFormal.Tools.A630EncounterLaws.ComponentIntegral
import MindFormal.Tools.A630EncounterLaws.RetainedGaussian
import MindFormal.Run.A595Trade.GaussianQuote

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix GroupsWorld A595Trade A617Market
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

/-- OM1.7's additional vector comparison, on each player's actual output
menu. The index contains every declared kind/horizon/action mode. Its
positive unequal rates determine the separate contraction factors, and
arbitrary joint blank covariance can correlate components and minds.
The Gaussian invariant law is constructed and unique among all
probability laws. Linear score means have exactly the displayed common
offset, including negative cost coefficients; the whole score array is
jointly Gaussian. Independent isotropic component increments give the
stated effective variance and product of full-menu choice integrals.
The positive-variance hold is explicit; zero reads are treated exactly.
All finite-start means and covariances are retained in RetainedGaussian.
This is the declared averaged vector reference. It supplies no native
vector acquisition certificate or additional payoff calibration. -/
@[clause "19.13" 16]
theorem result_19_13_16_L631 {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ i,Fintype (V i)] [∀ i,Fintype (Λ i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    [∀ i,Nonempty (QuotingOutput r i)] [∀ i,LinearOrder (QuotingOutput r i)]
    {H : Fin N → Type*} [∀ i,Fintype (H i)]
    (P : ∀ i,H i → ScalarReference) (U : ∀ i,H i → QuotingOutput r i → ℝ)
    (c₀ : ∀ i,QuotingOutput r i)
    (b : ∀ i,H i → OrthonormalBasis (QuotingOutput r i) ℝ
      (EuclideanSpace ℝ (QuotingOutput r i)))
    (hb : ∀ i h,b i h (c₀ i)=uniformVector) (w : ∀ i,H i → ℝ)
    (Q : Matrix (ComponentModes.Index H (QuotingOutput r))
      (ComponentModes.Index H (QuotingOutput r)) ℝ) (hQ : Q.PosSemidef)
    (Z : ℕ → Ω → EuclideanSpace ℝ (ComponentModes.Index H (QuotingOutput r)))
    (hZ : ∀ k,HasLaw (Z k) (multivariateGaussian 0 Q) μ) (independent : iIndepFun Z μ) :
    let ρ := ComponentModes.retention P c₀
    let m := ComponentModes.target P b U
    let S := retainedCov ρ Q
    RetainedGaussian ρ m Q Z μ ∧
    (∀ l k,S l k=Q l k/(1-ρ l*ρ k)) ∧
    (∀ i a,(∫ x,ComponentModes.read b w i a x ∂multivariateGaussian m S)=
      ComponentModes.mean P w U i a+ComponentModes.offset P w U i) ∧
    HasGaussianLaw (fun x (a : Σ i,QuotingOutput r i) ↦ ComponentModes.read b w a.1 a.2 x)
      (multivariateGaussian m S) ∧
    (∀ i,0≤ComponentModes.variance (C:=QuotingOutput r) P w i) ∧
    (Q=ComponentModes.blankCovariance P →
      (∀ i,0<ComponentModes.variance (C:=QuotingOutput r) P w i) →
      ∀ a : ∀ i,QuotingOutput r i,
        (multivariateGaussian m S).real
          {x | ∀ i,Quantal.winner (fun d ↦ ComponentModes.read b w i d x)=a i}=
          ∏ i,∫ z : ℝ,gaussianPDFReal 0 1 z*
            ∏ d : {d : QuotingOutput r i // d≠a i},normalCDF (z+
              (ComponentModes.mean P w U i (a i)-ComponentModes.mean P w U i d)/
                Real.sqrt (ComponentModes.variance (C:=QuotingOutput r) P w i))) ∧
    (∀ i,(∀ h,w i h=0) →
      (∀ x a,ComponentModes.read b w i a x=0) ∧
      (∀ a,ComponentModes.mean P w U i a=0)) := by
  dsimp only
  refine ⟨retained_gaussian (ComponentModes.retention_nonnegative P c₀)
    (ComponentModes.retention_lt_one P c₀) _ hQ Z hZ independent,
    fun _ _ ↦ rfl,ComponentModes.read_mean P b w U _,
    ComponentModes.joint_gaussian P b w U _,ComponentModes.variance_nonnegative P w,?_,?_⟩
  · intro hdiag positive a
    subst Q
    convert ComponentModes.component_product P U b w c₀ hb positive a using 1
    · rfl
    apply Finset.prod_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    apply Finset.prod_congr (by ext d; simp)
    intro d _
    rfl
  · intro i hw
    constructor
    · intro x a
      simp [ComponentModes.read_apply,hw]
    · intro a
      simp [ComponentModes.mean,hw]

end
end MindFormal.A630EncounterLaws
