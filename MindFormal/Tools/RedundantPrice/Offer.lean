import Mathlib.Tactic
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice

/-- The buyer enters funded; the counterparty's sole unit is reserved for this offer. -/
structure Settlement where
  buyerCash : ℚ
  sellerCash : ℚ
  buyerUnits : ℚ
  reservedUnits : ℚ
  deriving DecidableEq

def settle (accepted : Bool) : Settlement :=
  if accepted then ⟨3/4,1/4,1,0⟩ else ⟨1,0,0,1⟩

/-- Exactly one feasible quarter-price transfer occurs on acceptance. -/
theorem funded_execution (accepted : Bool) :
    0 ≤ (settle accepted).buyerCash ∧ 0 ≤ (settle accepted).sellerCash ∧
    0 ≤ (settle accepted).buyerUnits ∧ 0 ≤ (settle accepted).reservedUnits ∧
    (settle accepted).buyerCash+(settle accepted).sellerCash=1 ∧
    (settle accepted).buyerUnits+(settle accepted).reservedUnits=1 ∧
    ((settle accepted).buyerUnits=1 ↔ accepted=true) := by
  cases accepted <;> norm_num [settle]

end MindFormal.RedundantPrice
