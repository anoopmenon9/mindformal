import MindFormal.Tools.A630PaperPrograms.MP.Layout
import MindFormal.Tools.A630PaperPrograms.MT.Layout
import MindFormal.Tools.A630PaperPrograms.Control.Layout

set_option linter.style.header false
set_option maxRecDepth 10000

namespace MindFormal.A630PaperPrograms
open A595Paper

def layout : (test : Test) → CodeLayout (registerCount test) (gateCount test) (tapeSpan test)
  | .mp => MP.fixedLayout
  | .mt => MT.fixedLayout
  | .control => Control.fixedLayout

theorem layout_address_left (test : Test) (g : ℕ) :
    (layout test).address g 0 = ((program test).getD g (0, 0)).1 := by cases test <;> rfl
theorem layout_address_right (test : Test) (g : ℕ) :
    (layout test).address g 1 = ((program test).getD g (0, 0)).2 := by cases test <;> rfl
theorem layout_address_out (test : Test) (g : ℕ) :
    (layout test).address g 2 = 2 + g := by cases test <;> rfl

def listRegisters (xs : List Bool) : Registers := fun r ↦ xs[r]?
def initialMemory : Registers := listRegisters initialRegisters
def idealPrefix (test : Test) (g : ℕ) : List Bool :=
  execute ((program test).take g) initialRegisters

theorem execute_append (xs ys : List Gate) (rs : List Bool) :
    execute (xs ++ ys) rs = execute ys (execute xs rs) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons x xs ih => exact ih (executeGate rs x)

theorem take_successor {A : Type*} (xs : List A) (fallback : A) (k : ℕ) (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs.getD k fallback] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change x :: xs.take (k + 1) = (x :: xs.take k) ++ [xs.getD k fallback]
      rw [ih k (by simpa using hk)]
      rfl

theorem listRegisters_append (xs : List Bool) (b : Bool) :
    listRegisters (xs ++ [b]) = Function.update (listRegisters xs) xs.length (some b) := by
  funext r
  change (xs ++ [b])[r]? = Function.update (fun k ↦ xs[k]?) xs.length (some b) r
  by_cases he : r = xs.length
  · subst r; simp
  · rw [Function.update_of_ne he]
    by_cases hl : r < xs.length
    · exact List.getElem?_append_left hl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem idealPrefix_length (test : Test) (g : ℕ) (hg : g ≤ gateCount test) :
    (idealPrefix test g).length = 2 + g := by
  simp [idealPrefix, execute_length, initialRegisters, program_length, min_eq_left hg]

theorem idealPrefix_successor (test : Test) (g : ℕ) (hg : g < gateCount test) :
    idealPrefix test (g + 1) =
      executeGate (idealPrefix test g) ((program test).getD g (0, 0)) := by
  rw [idealPrefix, take_successor (program test) (0, 0) g (by simpa [program_length] using hg),
    execute_append]
  rfl

theorem memory_eq (test : Test) (g : ℕ) (hg : g ≤ gateCount test) :
    (layout test).memoryAt initialMemory g = listRegisters (idealPrefix test g) := by
  induction g with
  | zero => rfl
  | succ g ih =>
    have hgg : g < gateCount test := by omega
    rw [CodeLayout.memoryAt, ih (by omega), idealPrefix_successor test g hgg,
      layout_address_out, layout_address_left, layout_address_right]
    rw [executeGate, listRegisters_append, idealPrefix_length test g hgg.le]
    simp only [listRegisters, ← List.getD_eq_getElem?_getD, nor]

theorem operands_ready (test : Test) : (layout test).OperandsReady initialMemory := by
  intro g hg
  have hs := MP.topological_get (program test) 2 g (program_topological test)
    (by simpa [program_length] using hg)
  have hlen := idealPrefix_length test g hg.le
  have ha : (layout test).address g 0 < (idealPrefix test g).length := by
    rw [layout_address_left, hlen]; exact hs.1
  have hb : (layout test).address g 1 < (idealPrefix test g).length := by
    rw [layout_address_right, hlen]; exact hs.2
  refine ⟨(idealPrefix test g)[(layout test).address g 0]'ha,
    (idealPrefix test g)[(layout test).address g 1]'hb, ?_, ?_⟩
  · rw [memory_eq test g hg.le]; exact List.getElem?_eq_getElem ha
  · rw [memory_eq test g hg.le]; exact List.getElem?_eq_getElem hb

theorem listRegisters_read (xs : List Bool) (r : ℕ) (hr : r < xs.length) :
    listRegisters xs r = some (xs.getD r false) := by
  simp only [listRegisters, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
    Option.getD_some]

theorem final_memory (test : Test) :
    (layout test).memoryAt initialMemory (gateCount test) (gateCount test + 1) =
      some (evaluate test) := by
  rw [memory_eq test (gateCount test) le_rfl]
  have ht : (program test).take (gateCount test) = program test := by
    rw [← program_length test, List.take_length]
  have hp : idealPrefix test (gateCount test) = finalRegisters test := by
    unfold idealPrefix; rw [ht]; rfl
  rw [hp, listRegisters_read]
  · rw [evaluate, answer_last]
  · rw [finalRegisters, execute_length, program_length]
    simp only [initialRegisters, List.length_cons, List.length_nil]
    omega

/-- Every intermediate bit, generated valuation and counterexample flag is
actually a cell of the final encoded register bank, with the computed value.
This is pure data encoding; native execution is derived separately. -/
theorem encoded_registers (test : Test) (r : ℕ) (hr : r < registerCount test) :
    (layout test).data ((layout test).memoryAt initialMemory (gateCount test))
        ((layout test).reg r + r + 1) =
      registerAtom ((finalRegisters test)[r]?) := by
  rw [(layout test).read _ r hr, memory_eq test (gateCount test) le_rfl]
  have ht : (program test).take (gateCount test) = program test := by
    rw [← program_length test, List.take_length]
  simp only [idealPrefix, ht, listRegisters, finalRegisters]

theorem complete_layout {R G L : ℕ} (code : CodeLayout R G L) (hG : 0 < G)
    (initial : Registers) (ready : code.OperandsReady initial) :
    ∃ n bit, n ≤ 99 * (G + 2) * (L + 1)^3 ∧
      code.memoryAt initial G (code.address (G - 1) 2) = some bit ∧
      MachineRun norTable (norConfig (code.data initial) none none none 3 .findInstruction) n
        (norConfig (reportData (code.data (code.memoryAt initial G)) bit)
          none none none 1 .halt) := by
  cases G with
  | zero => omega
  | succ g => simpa only [Nat.add_sub_cancel] using code.complete_program initial ready

end MindFormal.A630PaperPrograms
