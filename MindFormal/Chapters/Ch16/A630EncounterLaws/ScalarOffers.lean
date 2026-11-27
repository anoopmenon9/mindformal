import MindTag
import MindFormal.Run.A630EncounterLaws.OfferBill

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade A617Market
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- OM1.6 on the actual output menus. The deterministic affine forcing
and independent private innovation streams give the displayed product
law, with every finite-menu rival. On an eligible native equal-offer
race, all cap violations, small gaps and failures of the full moving
query-score certificate are charged. Qualification and the actual V
label are conclusions of the race adapter. No stationary law of the
unrestricted mind, successful record or probability enclosure is an
input. Shared innovations are deliberately outside the product hold. -/
@[clause "19.13" 15]
theorem result_19_13_15_L631 {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ i,Fintype (V i)] [∀ i,Fintype (Λ i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    [∀ i,Nonempty (QuotingOutput r i)] [∀ i,LinearOrder (QuotingOutput r i)]
    (P : Fin N → ScalarReference) (U : ∀ i,QuotingOutput r i → ℝ)
    (c₀ : ∀ i,QuotingOutput r i)
    (b : ∀ i,OrthonormalBasis (QuotingOutput r i) ℝ (EuclideanSpace ℝ (QuotingOutput r i)))
    (hb : ∀ i,b i (c₀ i)=uniformVector)
    (Z : ∀ i,ℕ → Ω → EuclideanSpace ℝ (QuotingOutput r i))
    (hZ : ∀ i k,HasLaw (Z i k) (multivariateGaussian 0 (P i).Q) μ)
    (times : ∀ i,iIndepFun (Z i) μ)
    (privateStreams : iIndepFun (fun i ω ↦ fun k ↦ Z i k ω) μ)
    (H : ℝ≥0) (k : Fin N → ℕ)
    (A ν β error low high left right : Fin N → ℝ)
    (a : ∀ i,QuotingOutput r i) :
    let Y := fun i ω ↦ privateStationary ((P i).rho (c₀ i))
      ((b i).repr ((P i).target (U i))) (fun k ↦ Z i k ω)
    let values := fun i ω ↦ ((b i).repr.symm (Y i ω)).ofLp
    let p := ∏ i,∫ z : ℝ,gaussianPDFReal 0 1 z*
      ∏ d : {d : QuotingOutput r i // d≠a i},normalCDF (z+
        (P i).gain*(U i (a i)-U i d)/
          ((P i).blank/Real.sqrt (1-(P i).rhoMinus (C:=QuotingOutput r i)^2)))
    let certificate := {ω | ¬ ∀ i,EqualOfferBounds r H ω i (k i) (values i ω)
      (A i) (ν i) (β i) (error i) (low i) (high i) (left i) (right i)}
    let caps := {ω | ¬ ∀ i d,low i≤values i ω d ∧ values i ω d≤high i}
    let gaps := {ω | ¬ ∀ i d,d≠Quantal.winner (values i ω) →
      2*error i<β i*(values i ω (Quantal.winner (values i ω))-values i ω d)}
    (∀ i,HasLaw (Y i) (multivariateGaussian ((b i).repr ((P i).target (U i)))
      (retainedCov ((P i).rho (c₀ i)) (P i).Q)) μ) ∧
    μ.map (fun ω i ↦ Y i ω)=Measure.pi (fun i ↦
      multivariateGaussian ((b i).repr ((P i).target (U i)))
        (retainedCov ((P i).rho (c₀ i)) (P i).Q)) ∧
    μ.real {ω | ∀ i,Quantal.winner (values i ω)=a i}=p ∧
    |μ.real {ω | ∀ i,∃ t∈Icc (left i) (right i),
        (r.records H ω i false).val.val (k i)=(t,Sum.inl (a i).val)}-p| ≤
      μ.real certificate+μ.real caps+μ.real gaps := by
  dsimp only
  obtain ⟨hy,hmap,hp⟩ := private_scalar_distribution μ P U c₀ b hb Z hZ times privateStreams a
  refine ⟨hy,hmap,?_,?_⟩
  · convert hp using 1
    apply Finset.prod_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    apply Finset.prod_congr (by ext d; simp)
    intro d _
    rfl
  have hn := native_offer_bill r H k (fun i ω ↦
    ((b i).repr.symm (privateStationary ((P i).rho (c₀ i))
      ((b i).repr ((P i).target (U i))) (fun k ↦ Z i k ω))).ofLp)
    A ν β error low high left right a
  rw [hp] at hn
  convert hn using 1
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with z
  congr 1
  apply Finset.prod_congr (by ext d; simp)
  intro d _
  rfl

end
end MindFormal.A630EncounterLaws
