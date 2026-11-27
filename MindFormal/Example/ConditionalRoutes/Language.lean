import Mathlib.Tactic

set_option linter.style.header false

/-! The common finite interpretation. Negative literals are complements
under every valuation, rather than absence of their positive literals.
Training and native response facts are separate obligations. -/
namespace MindFormal.ConditionalRoutes

abbrev Content := Fin 11
def antecedent : Content := 0
def consequent : Content := 1
def negativeAntecedent : Content := 2
def negativeConsequent : Content := 3
def ifWord : Content := 4
def negativeWord : Content := 5
def queryCue : Content := 6
def conclusionRole : Content := 7
def endorse : Content := 8
def decline : Content := 9
def feedback : Content := 10

/-- `false` is MP and `true` is MT. These assignments are common to the
two preparations and to every valuation of the two atoms. -/
def premise (task : Bool) : Content :=
  if task then negativeConsequent else antecedent

def displayedConclusion (task : Bool) : Content :=
  if task then negativeAntecedent else consequent

def literalMeaning (p q : Bool) (i : Content) : Option Bool :=
  if i = antecedent then some p
  else if i = consequent then some q
  else if i = negativeAntecedent then some (!p)
  else if i = negativeConsequent then some (!q)
  else none

def toldConditional (p q : Bool) : Bool := (!p) || q

theorem negative_meanings (p q : Bool) :
    literalMeaning p q negativeAntecedent = some (!p) ∧
    literalMeaning p q negativeConsequent = some (!q) := by
  simp [literalMeaning,antecedent,consequent,negativeAntecedent,negativeConsequent]

/-- The displayed MP and MT conclusions are both valid under this one
interpretation. Native endorsement is not a field of this interpretation. -/
theorem interpreted_inferences (p q task : Bool)
    (hrule : toldConditional p q = true)
    (hpremise : literalMeaning p q (premise task) = some true) :
    literalMeaning p q (displayedConclusion task) = some true := by
  cases p <;> cases q <;> cases task <;>
    norm_num [toldConditional,literalMeaning,premise,displayedConclusion,
      antecedent,consequent,negativeAntecedent,negativeConsequent] at *

end MindFormal.ConditionalRoutes
