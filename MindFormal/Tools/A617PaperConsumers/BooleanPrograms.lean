import Mathlib

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers

def norBit (a b : Bool) : Bool := !(a || b)
abbrev NorInstruction := ℕ × ℕ × ℕ
def executeInstruction (r : ℕ → Bool) (g : NorInstruction) : ℕ → Bool :=
  Function.update r g.2.2 (norBit (r g.1) (r g.2.1))
def executeProgram (p : List NorInstruction) (a b : Bool) : ℕ → Bool :=
  p.foldl executeInstruction (fun i ↦ if i = 0 then a else if i = 1 then b else false)
def notProgram : List NorInstruction := [(0, 0, 2)]
def orProgram : List NorInstruction := [(0, 1, 2), (2, 2, 3)]
def andProgram : List NorInstruction := [(0, 0, 2), (1, 1, 3), (2, 3, 4)]
def ifProgram : List NorInstruction := [(0, 0, 2), (2, 1, 3), (3, 3, 4)]

theorem boolean_programs (a b : Bool) :
    executeProgram notProgram a b 2 = !a ∧
    executeProgram orProgram a b 3 = (a || b) ∧
    executeProgram andProgram a b 4 = (a && b) ∧
    executeProgram ifProgram a b 4 = (!a || b) ∧
    notProgram.length = 1 ∧ orProgram.length = 2 ∧ andProgram.length = 3 ∧ ifProgram.length = 3 :=
        by
  cases a <;> cases b <;> decide

def valuationRows : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true,
    true)]
def counterexampleFlag (minor conclusion : Bool → Bool → Bool) (p q : Bool) : Bool :=
  ((!p || q) && minor p q) && !(conclusion p q)
def consequenceBit (minor conclusion : Bool → Bool → Bool) : Bool :=
  !(valuationRows.any fun v ↦ counterexampleFlag minor conclusion v.1 v.2)
def consequenceCost (rows literalCost : ℕ) : ℕ := (10 + literalCost) * rows + 2 * (rows - 1) + 1

theorem consequence_programs :
    (∀ p q, counterexampleFlag (fun p _ ↦ p) (fun _ q ↦ q) p q = false) ∧
    (∀ p q, counterexampleFlag (fun _ q ↦ !q) (fun p _ ↦ !p) p q = false) ∧
    counterexampleFlag (fun _ q ↦ q) (fun p _ ↦ !p) true true = true ∧
    consequenceBit (fun p _ ↦ p) (fun _ q ↦ q) = true ∧
    consequenceBit (fun _ q ↦ !q) (fun p _ ↦ !p) = true ∧
    consequenceBit (fun _ q ↦ q) (fun p _ ↦ !p) = false ∧
    consequenceCost 4 0 = 47 ∧ consequenceCost 4 2 = 55 ∧ consequenceCost 4 1 = 51 := by
  decide

end MindFormal.A617PaperConsumers
