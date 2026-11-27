import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

set_option linter.style.header false

/-!
Literal persistent three-square paper. A glyph may be a product of data and
annotation tracks. A command writes one glyph at a visible offset or moves the
view one square. It cannot fetch an address or evaluate an instruction. The
initial tape and the finite command decoder are fixed before a run.
-/
namespace MindFormal.A595Paper

abbrev View (Γ : Type*) := Fin 3 → Γ

structure Tape (Γ : Type*) where
  cells : ℤ → Γ
  head : ℤ

inductive Command (Γ : Type*) where
  | write (offset : Fin 3) (glyph : Γ)
  | move (right : Bool)
  deriving DecidableEq, Fintype

def offset (i : Fin 3) : ℤ := (i.val : ℤ) - 1

def Tape.view {Γ : Type*} (s : Tape Γ) : View Γ := fun i ↦ s.cells (s.head + offset i)

def Tape.apply {Γ : Type*} (s : Tape Γ) : Command Γ → Tape Γ
  | .write i g => ⟨Function.update s.cells (s.head + offset i) g, s.head⟩
  | .move right => ⟨s.cells, s.head + if right then 1 else -1⟩

theorem write_head {Γ : Type*} (s : Tape Γ) (i : Fin 3) (g : Γ) :
    (s.apply (.write i g)).head = s.head := rfl

theorem write_glyph {Γ : Type*} (s : Tape Γ) (i : Fin 3) (g : Γ) :
    (s.apply (.write i g)).cells (s.head + offset i) = g := by
  simp [Tape.apply]

theorem write_preserves_elsewhere {Γ : Type*} (s : Tape Γ) (i : Fin 3) (g : Γ)
    (k : ℤ) (hk : k ≠ s.head + offset i) :
    (s.apply (.write i g)).cells k = s.cells k := by
  simp [Tape.apply, Function.update_of_ne hk]

theorem move_preserves_tape {Γ : Type*} (s : Tape Γ) (right : Bool) :
    (s.apply (.move right)).cells = s.cells := rfl

theorem move_unit {Γ : Type*} (s : Tape Γ) (right : Bool) :
    |(s.apply (.move right)).head - s.head| = 1 := by
  cases right <;> simp [Tape.apply]

/-- The persistent physical state after a finite command list. This definition
is not a premise that this list succeeds or occurs on a native run. -/
def execute {Γ : Type*} (s : Tape Γ) (commands : List (Command Γ)) : Tape Γ :=
  commands.foldl Tape.apply s

theorem execute_append {Γ : Type*} (s : Tape Γ) (xs ys : List (Command Γ)) :
    execute s (xs ++ ys) = execute (execute s xs) ys := List.foldl_append

theorem execute_next {Γ : Type*} (s : Tape Γ) (xs : List (Command Γ)) (c : Command Γ) :
    execute s (xs ++ [c]) = (execute s xs).apply c := by
  rw [execute_append]
  rfl

end MindFormal.A595Paper
