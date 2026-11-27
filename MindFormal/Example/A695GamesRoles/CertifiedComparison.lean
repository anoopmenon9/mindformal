import MindFormal.Example.A695GamesRoles.NativeComparison
import MindFormal.Example.A695GamesRoles.MovingPrimitives

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RetainedCalendar
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {epsilon : ℝ} {he : 0<epsilon}

/-- The complete finite comparison binds the moving primitive functions,
original rows, actual native experiments, strict-past returns, all focus
and output clocks, initial partner, and the two distinct scoring reads.
Only the explicitly supplied acquired preparation is fixed at entry. -/
structure CertifiedComparison (A : Arms carrierMultiplier carrier_positive he hB)
    (delta : ℝ) : Prop where
  scale : Scale epsilon
  primitive : ∀ a,MovingPrimitives a carrierMultiplier epsilon he
  sameWorld : (group (μ:=μ) (ℱ:=ℱ) carrierMultiplier carrier_positive true he).world=
    (group (μ:=μ) (ℱ:=ℱ) carrierMultiplier carrier_positive false he).world
  samePartner : ∀ᵐ ω∂μ,(A.native true).path 1 0 ω=(A.native false).path 1 0 ω
  floor : ∀ arm,A674GeneralNoise.FloorOnly (complete (A.regulator arm))
  histories : ∀ arm,∃ good : Set Ω,MeasurableSet good ∧
    μ.real goodᶜ ≤ min delta (1/1000000) ∧ ∀ ω∈good,NativeOutcome (A.regulator arm) ω
  probeGap : (∫ ω,probeLoss (A.regulator true) ω∂μ)-
    (∫ ω,probeLoss (A.regulator false) ω∂μ)=221/400
  returnError : |((∫ ω,totalReturn (A.native true) ω∂μ)-
    (∫ ω,totalReturn (A.native false) ω∂μ))-6| ≤ delta
  lossError : |((∫ ω,pathLoss (A.regulator true) ω∂μ)-
    (∫ ω,pathLoss (A.regulator false) ω∂μ))-71/400| ≤ delta
  betterReturn : (∫ ω,totalReturn (A.native false) ω∂μ)<(∫ ω,totalReturn (A.native true) ω∂μ)
  worsePathPrediction : (∫ ω,pathLoss (A.regulator false) ω∂μ)<(∫ ω,pathLoss (A.regulator true) ω∂μ)

theorem certified_comparison (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω,μ s=0→MeasurableSet[ℱ 0] s) {delta : ℝ} (hd : 0<delta) :
    ∃ (epsilon : ℝ) (he : 0<epsilon) (A : Arms carrierMultiplier carrier_positive he hB),
      CertifiedComparison A delta := by
  obtain ⟨epsilon,he,S,A,hg,hp,hr,hl,hR,hL⟩ := native_comparison hB hnull hd
  exact ⟨epsilon,he,A,⟨S,fun a ↦ moving_primitives a carrierMultiplier he,rfl,
    A.same_partner_initial,fun arm ↦ floor_only (A.regulator arm),hg,hp,hr,hl,hR,hL⟩⟩

end
end MindFormal.A695GamesRoles.Learner
