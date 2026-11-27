import MindFormal.Tools.A695LogicPaper.NaturalTables

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
open scoped BigOperators

abbrev Word := (k : Fin 4) × (Fin k.val → Port)

def Word.list (w : Word) : List Port := List.ofFn w.2

def wordDose (regime : Fin 3) (w : List Port) (i : Port) : ℚ :=
  if regime=0 then if w.contains i then 1 else 0
  else if regime=1 then w.count i else fadedDose w i

def wordRelation (regime : Fin 3) : Relation :=
  if regime=0 then star else if regime=1 then copy else fading

def wordCut (regime : Fin 3) : ℚ := ![1/6,1/12,7/100] regime

def wordGap (regime : Fin 3) : ℚ := ![1/18,1/48,47/12100] regime

def wordScore (regime : Fin 3) (w : List Port) : ℚ :=
  wordDose regime w 0/(1+∑ j:Port,wordDose regime w j)^2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
-- Kernel arithmetic checks the complete finite physical word instrument.
theorem word_margins : ∀ (r : Fin 3) (w : Word),
    (∀ i,0 ≤ wordDose r w.list i) ∧
    (∑ i,wordDose r w.list i) ≤ 3 ∧
    (∀ i,if w.list.contains i then 1/4 ≤ wordDose r w.list i
      else wordDose r w.list i=0) ∧
    (∀ i,¬w.list.contains i →
      if wordRelation r w.list i then
        2 ≤ i.val ∧ wordCut r+wordGap r ≤ wordScore r w.list
      else wordScore r w.list ≤ wordCut r-wordGap r ∨ i.val < 2) := by
  decide +kernel

theorem word_parameters : ∀ r : Fin 3,
    (0:ℚ) < wordCut r ∧ wordCut r < 1 ∧ 47/12100 ≤ wordGap r := by
  decide +kernel

theorem word_cardinality : Fintype.card Word=85 := by
  norm_num [Word,Fintype.card_sigma,Fintype.card_fun,Fin.sum_univ_succ]

end MindFormal.A695LogicPaper.Natural
