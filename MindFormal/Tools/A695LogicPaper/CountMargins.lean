import MindFormal.Tools.A695LogicPaper.WordDisplays

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
open scoped BigOperators

def countDose (w : Word) (i : Port) : ℚ := (w.list.count i:ℚ)/16

-- Every word is checked in the kernel; these are dose bounds, not a native winner.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
-- The complete 85-word rational check exceeds the default limit.
theorem count_dose_margins : ∀ (w : Word),
    (∀ i,0 ≤ countDose w i) ∧ (∑ i,countDose w i) ≤ 3/16 ∧
    ∀ i,if countTwo w.list i then 3/32+7/608 ≤
      countDose w i/(1+∑ j,countDose w j)
    else countDose w i/(1+∑ j,countDose w j) ≤ 1/17 := by
  decide +kernel

end MindFormal.A695LogicPaper.Natural
