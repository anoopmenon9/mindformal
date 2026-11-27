import MindFormal.Tools.A640SharedReports.NoiseScale
import MindFormal.Tools.ExcursionEvent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω J:Type*} [MeasurableSpace Ω] [Fintype J]
  {μ:Measure Ω} [IsProbabilityMeasure μ]

def primitiveGood (B:J→ℝ≥0→Ω→ℝ) (H:ℝ≥0) (amplitude budget:ℝ):Set Ω:=
  {ω | ∀ j t,t ≤ H → |amplitude*B j t ω| ≤ budget}

/-- The full original-source event is priced before any state enclosure
or successful-message induction. It includes preparation and every return
because the supremum runs from zero through H. -/
theorem primitiveGood_failure (B:J→ℝ≥0→Ω→ℝ) (hB:∀ j,IsBrownianReal (B j) μ)
    (H:ℝ≥0) (hH:0 < H) {budget allowance:ℝ} (hb:0 < budget)
    (hJ:1 ≤ Fintype.card J) (he:0 < allowance) (he1:allowance < 1):
    0 < gaussianScale budget H (Fintype.card J) allowance ∧
    μ.real (primitiveGood B H (gaussianScale budget H (Fintype.card J) allowance) budget)ᶜ
      ≤ allowance:=by
  have hJr:1 ≤ (Fintype.card J:ℝ):=by exact_mod_cast hJ
  have hs:0 < gaussianScale budget (H:ℝ) (Fintype.card J) allowance:=
    gaussianScale_positive hb (by exact_mod_cast hH) hJr he he1
  refine ⟨hs,?_⟩
  have hu:=brownian_excursion_union B hB H hH
    (fun _ ↦ gaussianScale budget H (Fintype.card J) allowance) (fun _ ↦ budget)
    (fun _ ↦ hs.le) (fun _ ↦ hb.le) (fun _ _ ↦ hb)
  have hp:=gaussian_union_price (H:=(H:ℝ)) hb (by exact_mod_cast hH) hJr he he1
  have hsum:(∑ j:J,excursionFailure H
      (gaussianScale budget H (Fintype.card J) allowance) budget)=allowance:=by
    simp only [excursionFailure,ite_eq_right hs.ne',Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simpa only [neg_div] using hp
  exact hu.trans_eq hsum

end
end MindFormal.A640SharedReports
