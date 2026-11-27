import MindFormal.Tools.A595Paper.ProgramComplete

set_option linter.style.header false
set_option maxRecDepth 10000

/-! The unpruned CR11.3 NOR programs. The only initial registers are two
zero bits. The counter advances through three actual six-gate computations;
no valuation list or completed verdict is an interpreter input. Every
temporary, counter bit and accumulated flag occupies a register on paper.
-/
namespace MindFormal.A630PaperPrograms

abbrev Gate := ℕ × ℕ
def nor (a b : Bool) : Bool := !(a || b)
def executeGate (r : List Bool) (g : Gate) : List Bool :=
  r ++ [nor (r.getD g.1 false) (r.getD g.2 false)]
def execute : List Gate → List Bool → List Bool
  | [], r => r
  | g :: gs, r => execute gs (executeGate r g)
def topological : List Gate → ℕ → Bool
  | [], _ => true
  | g :: gs, k => (g.1 < k && g.2 < k) && topological gs (k + 1)

inductive Test where
  | mp | mt | control
  deriving DecidableEq

instance : Fintype Test where
  elems := {.mp, .mt, .control}
  complete := by intro test; cases test <;> simp

abbrev Builder := StateM (List Gate)
def emit (a b : ℕ) : Builder ℕ := do
  let gs ← get
  set (gs ++ [(a, b)])
  return 2 + gs.length
def emitNot (a : ℕ) : Builder ℕ := emit a a
def emitOr (a b : ℕ) : Builder ℕ := do
  let n ← emit a b
  emitNot n
def emitAnd (a b : ℕ) : Builder ℕ := do
  let na ← emitNot a
  let nb ← emitNot b
  emit na nb
def emitImp (a b : ℕ) : Builder ℕ := do
  let na ← emitNot a
  let bad ← emit na b
  emitNot bad

def advance (high low : ℕ) : Builder (ℕ × ℕ) := do
  let newLow ← emitNot low
  let t ← emit high low
  let u ← emit high t
  let v ← emit low t
  let xnor ← emit u v
  let newHigh ← emitNot xnor
  return (newHigh, newLow)

def emitFlag (test : Test) (p q : ℕ) : Builder ℕ := do
  let conditional ← emitImp p q
  let minor ← match test with
    | .mp => pure p
    | .mt => emitNot q
    | .control => pure q
  let conclusion ← match test with
    | .mp => pure q
    | .mt | .control => emitNot p
  let negativeConclusion ← emitNot conclusion
  let premises ← emitAnd conditional minor
  emitAnd premises negativeConclusion

def enumerateFlags (test : Test) : ℕ → ℕ → ℕ →
    Builder (List (ℕ × ℕ) × List ℕ)
  | 0, p, q => do
    let flag ← emitFlag test p q
    return ([(p, q)], [flag])
  | n + 1, p, q => do
    let flag ← emitFlag test p q
    let next ← advance p q
    let rest ← enumerateFlags test n next.1 next.2
    return ((p, q) :: rest.1, flag :: rest.2)

def accumulate : List ℕ → Builder ℕ
  | [] => pure 0
  | x :: xs => xs.foldlM emitOr x

def build (test : Test) : Builder (List (ℕ × ℕ) × List ℕ × ℕ) := do
  let rows ← enumerateFlags test 3 0 1
  let bad ← accumulate rows.2
  let answer ← emitNot bad
  return (rows.1, rows.2, answer)

def program : Test → List Gate
  | .mp => [
    (0, 0), (2, 1), (3, 3), (1, 1), (4, 4),
    (0, 0), (6, 7), (8, 8), (5, 5), (9, 10),
    (1, 1), (0, 1), (0, 13), (1, 13), (14, 15),
    (16, 16), (17, 17), (18, 12), (19, 19), (12, 12),
    (20, 20), (17, 17), (22, 23), (24, 24), (21, 21),
    (25, 26), (12, 12), (17, 12), (17, 29), (12, 29),
    (30, 31), (32, 32), (33, 33), (34, 28), (35, 35),
    (28, 28), (36, 36), (33, 33), (38, 39), (40, 40),
    (37, 37), (41, 42), (28, 28), (33, 28), (33, 45),
    (28, 45), (46, 47), (48, 48), (49, 49), (50, 44),
    (51, 51), (44, 44), (52, 52), (49, 49), (54, 55),
    (56, 56), (53, 53), (57, 58), (11, 27), (60, 60),
    (61, 43), (62, 62), (63, 59), (64, 64), (65, 65)]
  | .mt => [
    (0, 0), (2, 1), (3, 3), (1, 1), (0, 0),
    (6, 6), (4, 4), (5, 5), (8, 9), (10, 10),
    (7, 7), (11, 12), (1, 1), (0, 1), (0, 15),
    (1, 15), (16, 17), (18, 18), (19, 19), (20, 14),
    (21, 21), (14, 14), (19, 19), (24, 24), (22, 22),
    (23, 23), (26, 27), (28, 28), (25, 25), (29, 30),
    (14, 14), (19, 14), (19, 33), (14, 33), (34, 35),
    (36, 36), (37, 37), (38, 32), (39, 39), (32, 32),
    (37, 37), (42, 42), (40, 40), (41, 41), (44, 45),
    (46, 46), (43, 43), (47, 48), (32, 32), (37, 32),
    (37, 51), (32, 51), (52, 53), (54, 54), (55, 55),
    (56, 50), (57, 57), (50, 50), (55, 55), (60, 60),
    (58, 58), (59, 59), (62, 63), (64, 64), (61, 61),
    (65, 66), (13, 31), (68, 68), (69, 49), (70, 70),
    (71, 67), (72, 72), (73, 73)]
  | .control => [
    (0, 0), (2, 1), (3, 3), (0, 0), (5, 5),
    (4, 4), (1, 1), (7, 8), (9, 9), (6, 6),
    (10, 11), (1, 1), (0, 1), (0, 14), (1, 14),
    (15, 16), (17, 17), (18, 18), (19, 13), (20, 20),
    (18, 18), (22, 22), (21, 21), (13, 13), (24, 25),
    (26, 26), (23, 23), (27, 28), (13, 13), (18, 13),
    (18, 31), (13, 31), (32, 33), (34, 34), (35, 35),
    (36, 30), (37, 37), (35, 35), (39, 39), (38, 38),
    (30, 30), (41, 42), (43, 43), (40, 40), (44, 45),
    (30, 30), (35, 30), (35, 48), (30, 48), (49, 50),
    (51, 51), (52, 52), (53, 47), (54, 54), (52, 52),
    (56, 56), (55, 55), (47, 47), (58, 59), (60, 60),
    (57, 57), (61, 62), (12, 29), (64, 64), (65, 46),
    (66, 66), (67, 63), (68, 68), (69, 69)]

theorem program_is_generated (test : Test) : program test = ((build test).run []).2 := by
  cases test <;> decide +kernel
def valuationRegisters (test : Test) : List (ℕ × ℕ) := ((build test).run []).1.1
def flagRegisters (test : Test) : List ℕ := ((build test).run []).1.2.1
def answerRegister (test : Test) : ℕ := ((build test).run []).1.2.2
def initialRegisters : List Bool := [false, false]
def finalRegisters (test : Test) := execute (program test) initialRegisters
def computedValuations (test : Test) : List (Bool × Bool) :=
  (valuationRegisters test).map fun r ↦
    ((finalRegisters test).getD r.1 false, (finalRegisters test).getD r.2 false)
def computedFlags (test : Test) : List Bool :=
  (flagRegisters test).map fun r ↦ (finalRegisters test).getD r false
def evaluate (test : Test) : Bool :=
  (finalRegisters test).getD (answerRegister test) false

def gateCount : Test → ℕ | .mp => 65 | .mt => 73 | .control => 69
def registerCount (test : Test) : ℕ := gateCount test + 2
def tapeSpan (test : Test) : ℕ :=
  registerCount test * (registerCount test + 4) + gateCount test * (3 * registerCount test + 8) + 11
def primitiveCap (test : Test) : ℕ := 600 * (gateCount test + 2) * (tapeSpan test + 1)^3 + 2

theorem program_length (test : Test) : (program test).length = gateCount test := by
  cases test <;> decide +kernel
theorem program_topological (test : Test) : topological (program test) 2 = true := by
  cases test <;> decide +kernel
theorem answer_last (test : Test) : answerRegister test = gateCount test + 1 := by
  cases test <;> decide +kernel
theorem native_counter_data (test : Test) :
    computedValuations test = [(false, false), (false, true), (true, false), (true, true)] := by
  cases test <;> decide +kernel
theorem complete_flag_data :
    computedFlags .mp = [false, false, false, false] ∧
    computedFlags .mt = [false, false, false, false] ∧
    computedFlags .control = [false, false, false, true] := by decide +kernel
theorem complete_answers : evaluate .mp = true ∧ evaluate .mt = true ∧
    evaluate .control = false := by decide +kernel
theorem resource_table :
    (gateCount .mp, registerCount .mp, tapeSpan .mp, primitiveCap .mp) =
      (65, 67, 18353, 248552556919732802) ∧
    (gateCount .mt, registerCount .mt, tapeSpan .mt, primitiveCap .mt) =
      (73, 75, 22945, 543667637094120002) ∧
    (gateCount .control, registerCount .control, tapeSpan .control, primitiveCap .control) =
      (69, 71, 20585, 371642612576385602) := by decide +kernel

def implication (p q : Bool) : Bool := !p || q
def flag : Test → Bool → Bool → Bool
  | .mp, p, q => implication p q && p && !q
  | .mt, p, q => implication p q && !q && !(!p)
  | .control, p, q => implication p q && q && !(!p)
def entails (test : Test) : Prop := ∀ p q, flag test p q = false
instance (test : Test) : Decidable (entails test) := inferInstanceAs (Decidable (∀ _ _, _))
theorem meaning_table : entails .mp ∧ entails .mt ∧ ¬ entails .control := by decide +kernel
theorem counter_matches_meaning (test : Test) :
    computedFlags test = (computedValuations test).map (fun v ↦ flag test v.1 v.2) := by
  cases test <;> decide +kernel

theorem executeGate_length (rs : List Bool) (g : Gate) :
    (executeGate rs g).length = rs.length + 1 := by simp [executeGate]
theorem execute_length (gs : List Gate) (rs : List Bool) :
    (execute gs rs).length = rs.length + gs.length := by
  induction gs generalizing rs with
  | nil => simp [execute]
  | cons g gs ih => rw [execute, ih, executeGate_length]; simp; omega

end MindFormal.A630PaperPrograms
