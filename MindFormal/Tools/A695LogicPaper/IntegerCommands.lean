import MindFormal.Tools.A695LogicPaper.WordCuts
import MindFormal.Tools.A695LogicPaper.SelectionCircuit

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram
open BooleanArithmetic

abbrev Values := ℕ → ℕ
abbrev Words (b : ℕ) := ℕ → Fin (b+1) → ℕ

/-- A finite arithmetic instruction has only register addresses.
Neither computed values nor a selected optimizer occur in its syntax. -/
inductive Operation where
  | add (x y : ℕ)
  | mul (x y : ℕ)
  | ge (x y : ℕ)
  | select (control x y : ℕ)
  deriving DecidableEq

def Operation.eval (v : Values) : Operation → ℕ
  | .add x y => v x+v y
  | .mul x y => v x*v y
  | .ge x y => (decide (v y≤v x)).toNat
  | .select c x y => if v c%2=1 then v y else v x

structure Command where
  destination : ℕ
  operation : Operation
  deriving DecidableEq

def Command.eval (v : Values) (c : Command) : Values :=
  Function.update v c.destination (c.operation.eval v)

def evaluate : List Command → Values → Values
  | [],v => v
  | c::cs,v => evaluate cs (c.eval v)

/-- This is the printed sufficient-width condition, including every
intermediate result of the actual unpruned instruction list. -/
def Fits (b : ℕ) : List Command → Values → Prop
  | [],_ => True
  | c::cs,v => c.operation.eval v<2^(b+1) ∧ Fits b cs (c.eval v)

def emit (b base zeroReg one : ℕ) (words : Words b) : Operation → WordProgram (b+1)
  | .add x y =>
    let adder := ripple (b+1) base (words x) (words y) zeroReg
    ⟨adder.code,adder.sum⟩
  | .mul x y =>
    let product := multiply (b+1) (b+1) base (words x) (words y) zeroReg
    ⟨product.code,fun i ↦ product.word (Fin.castAdd (b+1) i)⟩
  | .ge x y =>
    let comparison := compare (b+1) base (words x) (words y) one
    ⟨comparison.code,Fin.cons comparison.ge (fun _ : Fin b ↦ zeroReg)⟩
  | .select c x y =>
    let selection := selectWords (b+1) base (words x) (words y) (words c 0)
    ⟨selection.code,selection.word⟩

def readWords (b : ℕ) (words : Words b) (mem : Memory) : Values :=
  fun r ↦ wordValue (fun i ↦ mem (words r i))

theorem emit_count (b base zeroReg one : ℕ) (words : Words b) (op : Operation) :
    (emit b base zeroReg one words op).code.length≤100*(b+1)^2 := by
  cases op with
  | add x y =>
    dsimp only [emit]
    rw [ripple_count]
    nlinarith
  | mul x y =>
    exact (multiplier_fifty (b+1) base (words x) (words y) zeroReg).trans (by nlinarith)
  | ge x y =>
    dsimp only [emit]
    rw [compare_count]
    nlinarith
  | select c x y =>
    dsimp only [emit]
    rw [selectWords_count]
    nlinarith

theorem emit_destinations (b base zeroReg one : ℕ) (words : Words b) (op : Operation) :
    ∀ g∈(emit b base zeroReg one words op).code,base≤g.2.2 := by
  cases op with
  | add x y => exact ripple_destinations _ _ _ _ _
  | mul x y => exact multiply_destinations (b+1) (b+1) base (words x) (words y) zeroReg
  | ge x y => exact compare_destinations _ _ _ _ _
  | select c x y => exact selectWords_destinations _ _ _ _ _

theorem emit_preserves (b base zeroReg one : ℕ) (words : Words b) (op : Operation)
    (mem : Memory) (i : ℕ) (hi : i<base) :
    run (emit b base zeroReg one words op).code mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by
    have hh := emit_destinations b base zeroReg one words op g hg
    omega)

theorem emit_bound (b base zeroReg one : ℕ) (words : Words b) (op : Operation)
    (hz : zeroReg<base) (ho : one<base) :
    ∀ i,(emit b base zeroReg one words op).word i<
      base+(emit b base zeroReg one words op).code.length := by
  cases op with
  | add x y => simpa only [emit,ripple_count] using ripple_sum_bound (b+1) base _ _ zeroReg
  | mul x y =>
    intro i
    simpa only [emit,multiply_count] using
      multiply_word_bound (b+1) (b+1) base (words x) (words y) zeroReg hz (Fin.castAdd (b+1) i)
  | ge x y =>
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [emit,Fin.cons_zero,compare_count] using
        compare_bound (b+1) base (words x) (words y) one ho
    · simpa only [emit,Fin.cons_succ] using hz.trans_le
        (Nat.le_add_right base (compare (b+1) base (words x) (words y) one).code.length)
  | select c x y => simpa only [emit,selectWords_count] using
      selectWords_bound (b+1) base (words x) (words y) (words c 0)

/-- One arithmetic command is implemented by its represented gates. Width
is used only to rule out overflow, never as a desired answer premise. -/
theorem emit_correct (b base zeroReg one : ℕ) (words : Words b) (op : Operation)
    (hw : ∀ r i,words r i<base) (hz : zeroReg<base) (ho : one<base)
    (mem : Memory) (hzero : mem zeroReg=false) (hone : mem one=true)
    (hfit : op.eval (readWords b words mem)<2^(b+1)) :
    wordValue (fun i ↦ run (emit b base zeroReg one words op).code mem
      ((emit b base zeroReg one words op).word i))=op.eval (readWords b words mem) := by
  cases op with
  | add x y =>
    have hh := ripple_mod (b+1) base (words x) (words y) zeroReg (hw x) (hw y) hz mem
    dsimp only at hh
    simp only [hzero,Bool.toNat_false,Nat.add_zero] at hh
    simpa only [emit,Operation.eval,readWords] using hh.trans (Nat.mod_eq_of_lt hfit)
  | mul x y =>
    let product := multiply (b+1) (b+1) base (words x) (words y) zeroReg
    have hh := multiply_correct (b+1) (b+1) base (words x) (words y) zeroReg
      (hw x) (hw y) hz mem hzero
    have hl := wordValue_low (fun i ↦ run product.code mem (product.word i))
    rw [hh] at hl
    exact hl.trans (Nat.mod_eq_of_lt hfit)
  | ge x y =>
    let comparison := compare (b+1) base (words x) (words y) one
    let result := run comparison.code mem
    have hh := compare_correct (b+1) base (words x) (words y) one
      (hw x) (hw y) ho mem hone
    have hr : result comparison.ge=decide (readWords b words mem y≤readWords b words mem x) := by
      by_cases hge : readWords b words mem y≤readWords b words mem x
      · have he : result comparison.ge=true := hh.mpr hge
        simpa only [decide_eq_true hge] using he
      · have he : result comparison.ge=false := by
          cases hc : result comparison.ge with
          | false => rfl
          | true => exact (hge (hh.mp hc)).elim
        simpa only [decide_eq_false hge] using he
    have hzr : result zeroReg=false :=
      (compare_preserves (b+1) base (words x) (words y) one mem zeroReg hz).trans hzero
    have he : (fun i ↦ result ((emit b base zeroReg one words (.ge x y)).word i))=
        Fin.cons (result comparison.ge) (fun _ : Fin b ↦ false) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · exact hzr
    change wordValue (fun i ↦ result ((emit b base zeroReg one words (.ge x y)).word i))=_
    rw [he,wordValue,Fin.cons_zero]
    change (result comparison.ge).toNat+2*wordValue (fun _ : Fin b ↦ false)=_
    rw [wordValue_zero,Nat.mul_zero,Nat.add_zero,hr]
    rfl
  | select c x y =>
    have hh := selectWords_correct (b+1) base (words x) (words y) (words c 0)
      (hw x) (hw y) (hw c 0) mem
    have hp := wordValue_first (fun i ↦ mem (words c i))
    cases hc : mem (words c 0) with
    | false =>
      simp only [hc,Bool.toNat_false] at hp
      have he : (fun i ↦ run (emit b base zeroReg one words (.select c x y)).code mem
          ((emit b base zeroReg one words (.select c x y)).word i))=(fun i ↦ mem (words x i)) := by
        funext i
        simpa only [emit,hc,Bool.false_eq_true,ite_false] using hh i
      rw [he]
      simp only [Operation.eval,readWords,← hp,show ¬(0 : ℕ)=1 by omega,ite_false]
    | true =>
      simp only [hc,Bool.toNat_true] at hp
      have he : (fun i ↦ run (emit b base zeroReg one words (.select c x y)).code mem
          ((emit b base zeroReg one words (.select c x y)).word i))=(fun i ↦ mem (words y i)) := by
        funext i
        simpa only [emit,hc,ite_true] using hh i
      rw [he]
      simp only [Operation.eval,readWords,← hp,ite_true]

end MindFormal.A695LogicPaper.IntegerProgram
