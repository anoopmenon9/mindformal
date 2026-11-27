import MindFormal.Tools.A695LogicPaper.CycleEpisodes
import MindFormal.Tools.A695LogicPaper.WordDisplays

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
open scoped BigOperators

def cycleWordScore (w : Word) (i : Port) : ℚ :=
  wordDose 0 w.list (Cycle.predecessor i)/(1+∑ j:Port,wordDose 0 w.list j)^2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
-- The complete finite rational score test exceeds the default limit.
theorem cycle_word_scores : ∀ (w : Word) (i : Port),¬w.list.contains i →
    if cycle w.list i then 1/16 ≤ cycleWordScore w i else cycleWordScore w i=0 := by
  decide +kernel

end MindFormal.A695LogicPaper.Natural
