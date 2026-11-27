import MindTag
import MindFormal.Example.A695GamesRoles.CertifiedComparison

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Learner
open scoped NNReal

/-- A native existence witness for 19.17's headline, with the declared
acquired forecast read and common initial partner probe kept separate
from the complete finite primary benefit-minus-cost return. The same
world and initially prepared learning partner are used in both arms;
only the supplied acquired focal forecast preparation changes.
On positive-probability native histories the less accurate forecast
induces H and the partner's RYYY responses, while the accurate forecast
induces S and RRRR. The strict expected net-return advantage includes
all training returns and costs. CertifiedComparison additionally binds
the actual-path score and every moving primitive/original-noise fact. -/
@[clause "19.17" 1]
theorem result_19_17_1_L697 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    [ℱ.IsRightContinuous] {B : Sources→ℝ≥0→Ω→ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω,μ s=0→MeasurableSet[ℱ 0] s) :
    ∃ (epsilon : ℝ) (he : 0<epsilon) (A : Arms carrierMultiplier carrier_positive he hB),
      CertifiedComparison A (1/10000) ∧
      (∫ ω,probeLoss (A.regulator false) ω∂μ)<(∫ ω,probeLoss (A.regulator true) ω∂μ) ∧
      (∫ ω,totalReturn (A.native false) ω∂μ)<(∫ ω,totalReturn (A.native true) ω∂μ) ∧
      ∀ arm,∃ good : Set Ω,MeasurableSet good ∧ 0<μ.real good ∧
        ∀ ω∈good,NativeOutcome (A.regulator arm) ω := by
  obtain ⟨epsilon,he,A,C⟩ := certified_comparison hB hnull (by norm_num : (0:ℝ)<1/10000)
  refine ⟨epsilon,he,A,C,?_,C.betterReturn,?_⟩
  · linarith [C.probeGap]
  · intro arm
    obtain ⟨good,hm,hp,hs⟩ := C.histories arm
    refine ⟨good,hm,?_,hs⟩
    have hh := measureReal_compl (μ:=μ) hm
    simp only [probReal_univ] at hh
    have hb := hp.trans (min_le_right _ _)
    linarith

end
end MindFormal.A695GamesRoles
