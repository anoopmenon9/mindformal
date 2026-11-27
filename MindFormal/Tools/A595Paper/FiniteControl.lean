import MindFormal.Tools.A595Paper.LocalTape

set_option linter.style.header false

/-! A single tape control is implemented by literal three-square commands.
The control and data alphabets are finite and fixed. A transition changes
only its scanned data symbol and moves one square. Its implementation uses
Pending/Arrive/Ready annotations and five or six physical commands.
-/
namespace MindFormal.A595Paper

inductive Annotation (Q A : Type*) where
  | blank
  | ready (q : Q)
  | pending (q : Q) (newData : A) (right : Bool)
  | arrive (q : Q) (right : Bool)
  | done
  deriving DecidableEq, Fintype

abbrev Glyph (Q A : Type*) := A × Annotation Q A

structure Configuration (Q A : Type*) where
  tape : Tape A
  control : Q

abbrev Transition (Q A : Type*) := Q → A → Option (Q × A × Bool)

def direction (right : Bool) : ℤ := if right then 1 else -1

def destination (right : Bool) : Fin 3 := if right then 2 else 0

def origin (right : Bool) : Fin 3 := if right then 0 else 2

@[simp] theorem offset_center : offset 1 = 0 := rfl

@[simp] theorem offset_destination (right : Bool) :
    offset (destination right) = direction right := by
  cases right <;> rfl

@[simp] theorem offset_origin (right : Bool) : offset (origin right) = -direction right := by
  cases right <;> rfl

@[simp] theorem direction_ne_zero (right : Bool) : direction right ≠ 0 := by
  cases right <;> norm_num [direction]

def Configuration.pack {Q A : Type*} (c : Configuration Q A) : Tape (Glyph Q A) :=
  ⟨fun z ↦ (c.tape.cells z, if z = c.tape.head then .ready c.control else .blank),
    c.tape.head⟩

def Configuration.step {Q A : Type*} (c : Configuration Q A)
    (q : Q) (s : A) (right : Bool) : Configuration Q A :=
  ⟨⟨Function.update c.tape.cells c.tape.head s, c.tape.head + direction right⟩, q⟩

/-- On malformed views the table makes a literal idempotent center write.
Every branch, including malformed input, is still a permitted motor command. -/
def localTable {Q A : Type*} [DecidableEq Q] [DecidableEq A]
    (δ : Transition Q A) (v : View (Glyph Q A)) : Command (Glyph Q A) :=
  match (v 1).2 with
  | .ready q => match δ q (v 1).1 with
    | none => .write 1 ((v 1).1, .done)
    | some (q', s, right) => .write 1 ((v 1).1, .pending q' s right)
  | .pending q s right =>
    if (v 1).1 ≠ s then .write 1 (s, .pending q s right)
    else if (v (destination right)).2 ≠ .arrive q right then
      .write (destination right) ((v (destination right)).1, .arrive q right)
    else .move right
  | .arrive q right =>
    if (v (origin right)).2 ≠ .blank then
      .write (origin right) ((v (origin right)).1, .blank)
    else .write 1 ((v 1).1, .ready q)
  | _ => .write 1 (v 1)

/-- The concrete execution relation carries its length and verifies the
table at every command. It is used to prove algorithms, never supplied as
a physical success hypothesis. -/
inductive LocalRun {Γ : Type*} (table : View Γ → Command Γ) :
    Tape Γ → ℕ → Tape Γ → Prop where
  | nil (s) : LocalRun table s 0 s
  | cons {s t u n} (head : s.apply (table s.view) = t)
      (tail : LocalRun table t n u) : LocalRun table s (n + 1) u

theorem LocalRun.append {Γ : Type*} {table : View Γ → Command Γ} {s t u : Tape Γ}
    {m n : ℕ} (h : LocalRun table s m t) (k : LocalRun table t n u) :
    LocalRun table s (m + n) u := by
  induction h with
  | nil => simpa using k
  | cons he ht ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using LocalRun.cons he (ih k)

def localIterate {Γ : Type*} (table : View Γ → Command Γ) : ℕ → Tape Γ → Tape Γ
  | 0, s => s
  | n + 1, s => localIterate table n (s.apply (table s.view))

theorem LocalRun.iterate {Γ : Type*} {table : View Γ → Command Γ} {s t : Tape Γ}
    {n : ℕ} (h : LocalRun table s n t) : localIterate table n s = t := by
  induction h with
  | nil => rfl
  | cons he ht ih => simpa only [localIterate, he] using ih

theorem localIterate_add {Γ : Type*} (table : View Γ → Command Γ) (m n : ℕ) (s : Tape Γ) :
    localIterate table (m + n) s = localIterate table n (localIterate table m s) := by
  induction m generalizing s with
  | zero => simp [localIterate]
  | succ m ih => simpa only [Nat.succ_add, localIterate] using ih (s.apply (table s.view))

end MindFormal.A595Paper
