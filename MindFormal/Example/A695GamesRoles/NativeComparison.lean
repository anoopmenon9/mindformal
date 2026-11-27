import MindFormal.Example.A695GamesRoles.NativeOutcome

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RetainedCalendar
open scoped NNReal

def carrierMultiplier : ℕ := 1000000000000
theorem carrier_positive : 0<carrierMultiplier := by norm_num [carrierMultiplier]
theorem carrier_small : 28/(carrierMultiplier:ℝ) ≤ 1/1000000000 := by norm_num [carrierMultiplier]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω,μ s=0→MeasurableSet[ℱ 0] s)

include hnull in
/-- The construction has arbitrary finite probability and expectation
accuracy while retaining strictly positive learning and original noise.
Both arms use the same world and the same initially prepared partner. -/
theorem native_comparison {delta : ℝ} (hd : 0<delta) :
    ∃ (epsilon : ℝ) (he : 0<epsilon),Scale epsilon ∧
      ∃ A : Arms carrierMultiplier carrier_positive he hB,
        (∀ arm,∃ good : Set Ω,MeasurableSet good ∧ μ.real goodᶜ ≤ min delta (1/1000000) ∧
          ∀ ω∈good,NativeOutcome (A.regulator arm) ω) ∧
        ((∫ ω,probeLoss (A.regulator true) ω∂μ)-
          (∫ ω,probeLoss (A.regulator false) ω∂μ)=221/400) ∧
        |((∫ ω,totalReturn (A.native true) ω∂μ)-
          (∫ ω,totalReturn (A.native false) ω∂μ))-6| ≤ delta ∧
        |((∫ ω,pathLoss (A.regulator true) ω∂μ)-
          (∫ ω,pathLoss (A.regulator false) ω∂μ))-71/400| ≤ delta ∧
        (∫ ω,totalReturn (A.native false) ω∂μ)<(∫ ω,totalReturn (A.native true) ω∂μ) ∧
        (∫ ω,pathLoss (A.regulator false) ω∂μ)<(∫ ω,pathLoss (A.regulator true) ω∂μ) := by
  obtain ⟨epsilon,S,hprice⟩ := scale_exists (lt_min (div_pos hd (by norm_num)) (by norm_num) :
    0 < min (delta/1000) (1/1000000:ℝ))
  let he := S.range.1
  obtain ⟨A⟩ := arms_exists carrierMultiplier carrier_positive he hB hnull
  have hp1 : failurePrice epsilon ≤ delta/1000 := hprice.trans (min_le_left _ _)
  have hp2 : failurePrice epsilon ≤ 1/1000000 := hprice.trans (min_le_right _ _)
  have hgood : ∀ arm,∃ good : Set Ω,MeasurableSet good ∧ μ.real goodᶜ ≤ min delta (1/1000000) ∧
      ∀ ω∈good,NativeOutcome (A.regulator arm) ω := by
    intro arm
    obtain ⟨good,hm,hp,hs⟩ := outcome_probability S (A.regulator arm) carrier_small
    exact ⟨good,hm,hp.trans ((failure_bound (he:=he)).trans
      (le_min (hp1.trans (by linarith)) hp2)),hs⟩
  have hR := fun arm ↦ (native_mean_errors S (A.regulator arm) carrier_small).1
  have hL := fun arm ↦ (native_mean_errors S (A.regulator arm) carrier_small).2
  have hRT := hR true
  have hRF := hR false
  have hLT := hL true
  have hLF := hL false
  norm_num only [ite_true,Bool.false_eq_true,ite_false] at hRT hRF hLT hLF
  have hret : |((∫ ω,totalReturn (A.native true) ω∂μ)-
      (∫ ω,totalReturn (A.native false) ω∂μ))-6| ≤ 112*failurePrice epsilon := by
    have hh := abs_sub_le ((∫ ω,totalReturn (A.native true) ω∂μ)-(10+3*duration epsilon))
      0 ((∫ ω,totalReturn (A.native false) ω∂μ)-(4+3*duration epsilon))
    norm_num only [sub_zero,zero_sub,abs_neg] at hh
    have heq : ((∫ ω,totalReturn (A.native true) ω∂μ)-(10+3*duration epsilon))-
        ((∫ ω,totalReturn (A.native false) ω∂μ)-(4+3*duration epsilon))=
        ((∫ ω,totalReturn (A.native true) ω∂μ)-(∫ ω,totalReturn (A.native false) ω∂μ))-6 := by ring
    rw [heq] at hh
    linarith
  have hloss : |((∫ ω,pathLoss (A.regulator true) ω∂μ)-
      (∫ ω,pathLoss (A.regulator false) ω∂μ))-71/400| ≤ 2*failurePrice epsilon := by
    have hh := abs_sub_le ((∫ ω,pathLoss (A.regulator true) ω∂μ)-(3/16:ℝ))
      0 ((∫ ω,pathLoss (A.regulator false) ω∂μ)-(1/100:ℝ))
    norm_num only [sub_zero,zero_sub,abs_neg] at hh
    have heq : ((∫ ω,pathLoss (A.regulator true) ω∂μ)-(3/16:ℝ))-
        ((∫ ω,pathLoss (A.regulator false) ω∂μ)-(1/100:ℝ))=
        ((∫ ω,pathLoss (A.regulator true) ω∂μ)-
          (∫ ω,pathLoss (A.regulator false) ω∂μ))-71/400 := by ring
    rw [heq] at hh
    linarith
  refine ⟨epsilon,he,S,A,hgood,?_,?_,?_,?_,?_⟩
  · rw [integral_congr_ae (probe_loss_exact (L:=A.regulator true)),
      integral_congr_ae (probe_loss_exact (L:=A.regulator false))]
    norm_num [forecast]
  · exact hret.trans (by linarith)
  · exact hloss.trans (by linarith)
  · linarith [(abs_le.mp hret).1]
  · linarith [(abs_le.mp hloss).1]

end
end MindFormal.A695GamesRoles.Learner
