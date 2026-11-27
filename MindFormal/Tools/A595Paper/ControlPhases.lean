import MindFormal.Tools.A595Paper.FiniteControl

set_option linter.style.header false

namespace MindFormal.A595Paper

variable {Q A : Type*} [DecidableEq Q] [DecidableEq A]

theorem direction_def (right : Bool) : direction right = (if right then 1 else -1) := rfl

@[ext] theorem tape_ext {Γ : Type*} {s t : Tape Γ}
    (hc : s.cells = t.cells) (hh : s.head = t.head) : s = t := by
  cases s
  cases t
  cases hc
  cases hh
  rfl

def decorate (s : Tape A) (a : Annotation Q A) : Tape (Glyph Q A) :=
  ⟨fun z ↦ (s.cells z, if z = s.head then a else .blank), s.head⟩

def pendingTape (c : Configuration Q A) (data : A) (q : Q) (s : A) (right : Bool) :
    Tape (Glyph Q A) :=
  decorate ⟨Function.update c.tape.cells c.tape.head data, c.tape.head⟩ (.pending q s right)

def arrivalTape (c : Configuration Q A) (q : Q) (s : A) (right : Bool) :
    Tape (Glyph Q A) :=
  (pendingTape c s q s right).apply
    (.write (destination right) (c.tape.cells (c.tape.head + direction right), .arrive q right))

def landedTape (c : Configuration Q A) (q : Q) (s : A) (right : Bool) :
    Tape (Glyph Q A) := (arrivalTape c q s right).apply (.move right)

def clearedTape (c : Configuration Q A) (q : Q) (s : A) (right : Bool) :
    Tape (Glyph Q A) := decorate (c.step q s right).tape (.arrive q right)

theorem ready_command (δ : Transition Q A) (c : Configuration Q A)
    (q : Q) (s : A) (right : Bool)
    (hδ : δ c.control (c.tape.cells c.tape.head) = some (q, s, right)) :
    localTable δ c.pack.view =
      .write 1 (c.tape.cells c.tape.head, .pending q s right) := by
  simp [localTable, Configuration.pack, Tape.view, hδ]

omit [DecidableEq Q] [DecidableEq A] in
theorem ready_write (c : Configuration Q A) (q : Q) (s : A) (right : Bool) :
    c.pack.apply (.write 1 (c.tape.cells c.tape.head, .pending q s right)) =
      pendingTape c (c.tape.cells c.tape.head) q s right := by
  apply tape_ext
  · funext z
    by_cases hz : z = c.tape.head
    · subst z
      simp [Tape.apply, Configuration.pack, pendingTape, decorate]
    · simp [Tape.apply, Configuration.pack, pendingTape, decorate, hz]
  · rfl

theorem pending_data_command (δ : Transition Q A) (c : Configuration Q A)
    (data : A) (q : Q) (s : A) (right : Bool) (hne : data ≠ s) :
    localTable δ (pendingTape c data q s right).view =
      .write 1 (s, .pending q s right) := by
  simp [localTable, pendingTape, decorate, Tape.view, hne]

omit [DecidableEq Q] [DecidableEq A] in
theorem pending_data_write (c : Configuration Q A)
    (data : A) (q : Q) (s : A) (right : Bool) :
    (pendingTape c data q s right).apply (.write 1 (s, .pending q s right)) =
      pendingTape c s q s right := by
  apply tape_ext
  · funext z
    by_cases hz : z = c.tape.head
    · subst z
      simp [Tape.apply, pendingTape, decorate]
    · simp [Tape.apply, pendingTape, decorate, hz]
  · rfl

theorem pending_arrive_command (δ : Transition Q A) (c : Configuration Q A)
    (q : Q) (s : A) (right : Bool) :
    localTable δ (pendingTape c s q s right).view =
      .write (destination right)
        (c.tape.cells (c.tape.head + direction right), .arrive q right) := by
  have hn : c.tape.head + direction right ≠ c.tape.head := by
    simp
  simp [localTable, pendingTape, decorate, Tape.view, hn]

theorem arrive_move_command (δ : Transition Q A) (c : Configuration Q A)
    (q : Q) (s : A) (right : Bool) :
    localTable δ (arrivalTape c q s right).view = .move right := by
  have hn : c.tape.head + direction right ≠ c.tape.head := by
    simp
  simp [localTable, arrivalTape, pendingTape, decorate, Tape.apply, Tape.view, Ne.symm hn]

theorem landed_erase_command (δ : Transition Q A) (c : Configuration Q A)
    (q : Q) (s : A) (right : Bool) :
    localTable δ (landedTape c q s right).view = .write (origin right) (s, .blank) := by
  have hn : c.tape.head + direction right ≠ c.tape.head := by
    simp
  simp [localTable, landedTape, arrivalTape, pendingTape, decorate, Tape.apply, Tape.view,
    ← direction_def, Ne.symm hn]

omit [DecidableEq Q] [DecidableEq A] in
theorem landed_erase (c : Configuration Q A) (q : Q) (s : A) (right : Bool) :
    (landedTape c q s right).apply (.write (origin right) (s, .blank)) =
      clearedTape c q s right := by
  have hn : c.tape.head + direction right ≠ c.tape.head := by
    simp
  apply tape_ext
  · funext z
    by_cases hz : z = c.tape.head
    · subst z
      simp [landedTape, arrivalTape, pendingTape, clearedTape, Configuration.step,
        decorate, Tape.apply, ← direction_def, Ne.symm hn]
    · by_cases hd : z = c.tape.head + direction right
      · subst z
        simp [landedTape, arrivalTape, pendingTape, clearedTape, Configuration.step,
          decorate, Tape.apply, ← direction_def, hn]
      · simp [landedTape, arrivalTape, pendingTape, clearedTape, Configuration.step,
          decorate, Tape.apply, ← direction_def, hz, hd]
  · rfl

theorem cleared_ready_command (δ : Transition Q A) (c : Configuration Q A)
    (q : Q) (s : A) (right : Bool) :
    localTable δ (clearedTape c q s right).view =
      .write 1 (c.tape.cells (c.tape.head + direction right), .ready q) := by
  have hn : c.tape.head + direction right ≠ c.tape.head := by
    simp
  simp [localTable, clearedTape, Configuration.step, decorate, Tape.view, hn, Ne.symm hn]

omit [DecidableEq Q] [DecidableEq A] in
theorem cleared_ready (c : Configuration Q A) (q : Q) (s : A) (right : Bool) :
    (clearedTape c q s right).apply
      (.write 1 (c.tape.cells (c.tape.head + direction right), .ready q)) =
      (c.step q s right).pack := by
  have hn : c.tape.head + direction right ≠ c.tape.head := by
    simp
  apply tape_ext
  · funext z
    by_cases hz : z = c.tape.head + direction right
    · subst z
      simp [clearedTape, Configuration.step, Configuration.pack, decorate, Tape.apply, hn]
    · simp [clearedTape, Configuration.step, Configuration.pack, decorate, Tape.apply, hz]
  · rfl

end MindFormal.A595Paper
