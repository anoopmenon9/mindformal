import MindFormal.Chapters.Ch10.A595Paper.FixedLayout
import MindFormal.Chapters.Ch10.L82.ProgramTruth

set_option linter.style.header false

namespace MindFormal.A595Paper
open Logic.L82.Paper

def listRegisters (xs : List Bool) : Registers := fun r ↦ xs[r]?

def initialMemory (query profile : ℕ) : Registers := listRegisters (initialRegisters query profile)

def idealPrefix (query profile g : ℕ) : List Bool :=
  Logic.L82.Paper.execute (program.take g) (initialRegisters query profile)

theorem execute_append_program (xs ys : List Gate) (rs : List Bool) :
    Logic.L82.Paper.execute (xs ++ ys) rs =
      Logic.L82.Paper.execute ys (Logic.L82.Paper.execute xs rs) := by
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
  · subst r
    simp
  · rw [Function.update_of_ne he]
    by_cases hl : r < xs.length
    · exact List.getElem?_append_left hl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem idealPrefix_length (query profile g : ℕ) (hg : g ≤ 197) :
    (idealPrefix query profile g).length = 11 + g := by
  simp only [idealPrefix, execute_length, initial_register_count, List.length_take, gate_count,
    min_eq_left hg]

theorem idealPrefix_successor (query profile g : ℕ) (hg : g < 197) :
    idealPrefix query profile (g + 1) =
      executeGate (idealPrefix query profile g) (program.getD g (0, 0)) := by
  rw [idealPrefix, take_successor program (0, 0) g (by simpa only [gate_count] using hg),
    execute_append_program]
  rfl

theorem fixed_memory_eq (query profile g : ℕ) (hg : g ≤ 197) :
    fixedLayout.memoryAt (initialMemory query profile) g =
      listRegisters (idealPrefix query profile g) := by
  induction g with
  | zero => rfl
  | succ g ih =>
    have hgg : g < 197 := by omega
    rw [CodeLayout.memoryAt, ih (by omega), idealPrefix_successor query profile g hgg]
    change Function.update (listRegisters (idealPrefix query profile g)) (11 + g)
      (some (!(((listRegisters (idealPrefix query profile g))
        (program.getD g (0, 0)).1).getD false ||
        ((listRegisters (idealPrefix query profile g)) (program.getD g (0, 0)).2).getD false))) = _
    rw [executeGate, listRegisters_append, idealPrefix_length query profile g hgg.le]
    simp only [listRegisters, ← List.getD_eq_getElem?_getD, nor]

theorem fixed_operands_ready (query profile : ℕ) :
    fixedLayout.OperandsReady (initialMemory query profile) := by
  intro g hg
  have hs := fixed_sources_topological g hg
  have hlen := idealPrefix_length query profile g hg.le
  have ha : fixedAddress g 0 < (idealPrefix query profile g).length := by omega
  have hb : fixedAddress g 1 < (idealPrefix query profile g).length := by omega
  refine ⟨(idealPrefix query profile g)[fixedAddress g 0]'ha,
    (idealPrefix query profile g)[fixedAddress g 1]'hb, ?_, ?_⟩
  · rw [fixed_memory_eq query profile g hg.le]
    exact List.getElem?_eq_getElem ha
  · rw [fixed_memory_eq query profile g hg.le]
    exact List.getElem?_eq_getElem hb

theorem listRegisters_read (xs : List Bool) (r : ℕ) (hr : r < xs.length) :
    listRegisters xs r = some (xs.getD r false) := by
  simp only [listRegisters, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
    Option.getD_some]

theorem fixed_final_memory (query profile : ℕ) :
    fixedLayout.memoryAt (initialMemory query profile) 197 207 = some (evaluate query profile) := by
  have hm := congrFun (fixed_memory_eq query profile 197 le_rfl) 207
  have ht : program.take 197 = program := by rw [← gate_count, List.take_length]
  have hp : idealPrefix query profile 197 =
      Logic.L82.Paper.execute program (initialRegisters query profile) :=
    congrArg (fun gs ↦ Logic.L82.Paper.execute gs (initialRegisters query profile)) ht
  have hi : 207 < (Logic.L82.Paper.execute program (initialRegisters query profile)).length := by
    rw [final_register_count]
    omega
  exact hm.trans ((congrArg (fun xs ↦ listRegisters xs 207) hp).trans
    (listRegisters_read _ 207 hi))

end MindFormal.A595Paper
