import MindFormal.Tools.A695LogicPaper.PairEpisodes
import MindFormal.Tools.A695LogicPaper.WordDisplays

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
open scoped BigOperators

def pairRelation (r : Fin 3) : Relation := if r=1 then crowded else classical

def pairCut (r : Fin 3) : ℚ := ![1/32,1/6,3333/100000000] r

def pairGap (r : Fin 3) : ℚ := ![1/32,1/18,3333/100000000] r

def pairWordScore (w : Word) (i : Port) : ℚ :=
  wordDose 0 w.list (Pair.predecessor i)/(1+∑ j:Port,wordDose 0 w.list j)^2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
-- Every absent-port score in all three finite batteries is kernel checked.
theorem pair_word_scores : ∀ (r : Fin 3) (w : Word) (i : Port),¬w.list.contains i →
    if pairRelation r w.list i then pairCut r+pairGap r ≤ pairWordScore w i
    else pairWordScore w i ≤ pairCut r-pairGap r := by
  decide +kernel

theorem pair_parameters : ∀ r : Fin 3,
    (0:ℚ) < pairCut r ∧ pairCut r < 1 ∧ 3333/100000000 ≤ pairGap r := by
  decide +kernel

theorem pair_extensive : ∀ (r : Fin 3) (w : Word) (i : Port),
    w.list.contains i → pairRelation r w.list i := by decide +kernel

end MindFormal.A695LogicPaper.Natural
