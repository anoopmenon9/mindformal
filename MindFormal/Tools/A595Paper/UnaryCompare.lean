import MindFormal.Tools.A595Paper.Scans

set_option linter.style.header false

/-! The fixed unary-address comparator. Addresses are strokes on the
data track. Control holds only a phase and a Boolean comparison result.
The source field lies to the right of the candidate register field.
Both fields are restored before returning to the caller.
-/
namespace MindFormal.A595Paper

inductive Atom where
  | blank | bank | register | instruction | field | separator | finish | report
  | bit (value : Bool)
  | stroke
  deriving DecidableEq, Fintype

structure Cell where
  atom : Atom
  marked : Bool := false
  source : Bool := false
  candidate : Bool := false
  current : Bool := false
  deriving DecidableEq, Fintype

inductive CompareState where
  | scanA | seekB | scanB | seekA | seekBEnd | scanBEnd
  | restoreSeekA (equal : Bool)
  | restoreA (equal : Bool)
  | restoreSeekB (equal : Bool)
  | restoreB (equal : Bool)
  | finish (equal : Bool)
  deriving DecidableEq, Fintype

def compareTable : Transition CompareState Cell
  | .scanA, c =>
    if c.atom = .stroke then
      if c.marked then some (.scanA, c, true)
      else some (.seekB, {c with marked := true}, false)
    else some (.seekBEnd, c, false)
  | .seekB, c =>
    if c.candidate then some (.scanB, c, true) else some (.seekB, c, false)
  | .scanB, c =>
    if c.atom = .stroke then
      if c.marked then some (.scanB, c, true)
      else some (.seekA, {c with marked := true}, true)
    else some (.restoreSeekA false, c, true)
  | .seekA, c =>
    if c.source then some (.scanA, c, true) else some (.seekA, c, true)
  | .seekBEnd, c =>
    if c.candidate then some (.scanBEnd, c, true) else some (.seekBEnd, c, false)
  | .scanBEnd, c =>
    if c.atom = .stroke ∧ c.marked = true then some (.scanBEnd, c, true)
    else some (.restoreSeekA (decide (c.atom ≠ .stroke)), c, true)
  | .restoreSeekA equal, c =>
    if c.source then some (.restoreA equal, c, true)
    else some (.restoreSeekA equal, c, true)
  | .restoreA equal, c =>
    if c.atom = .stroke then some (.restoreA equal, {c with marked := false}, true)
    else some (.restoreSeekB equal, c, false)
  | .restoreSeekB equal, c =>
    if c.candidate then some (.restoreB equal, c, true)
    else some (.restoreSeekB equal, c, false)
  | .restoreB equal, c =>
    if c.atom = .stroke then some (.restoreB equal, {c with marked := false}, true)
    else some (.finish equal, c, true)
  | .finish _, _ => none

/-- Local encoding conditions for two finite unary fields. These are
properties of data on paper, not bounds or successful paths supplied by
the world. Other fields in the intervening span may contain arbitrary data. -/
structure CompareFields (f : ℤ → Cell) (a b : ℤ) (na nb : ℕ) : Prop where
  source : ∀ z, (f z).source = true ↔ z = a
  candidate : ∀ z, (f z).candidate = true ↔ z = b
  separated : b + nb + 1 < a
  aStroke : ∀ k < na, (f (a + k + 1)).atom = .stroke
  bStroke : ∀ k < nb, (f (b + k + 1)).atom = .stroke
  aEnd : (f (a + na + 1)).atom ≠ .stroke
  bEnd : (f (b + nb + 1)).atom ≠ .stroke
  aClean : ∀ k < na, (f (a + k + 1)).marked = false
  bClean : ∀ k < nb, (f (b + k + 1)).marked = false

def progress (f : ℤ → Cell) (a b : ℤ) (i j : ℕ) (z : ℤ) : Cell :=
  if (a < z ∧ z ≤ a + i) ∨ (b < z ∧ z ≤ b + j) then {f z with marked := true}
  else f z

@[simp] theorem progress_atom (f : ℤ → Cell) (a b : ℤ) (i j : ℕ) (z : ℤ) :
    (progress f a b i j z).atom = (f z).atom := by simp [progress]; split <;> rfl

@[simp] theorem progress_source (f : ℤ → Cell) (a b : ℤ) (i j : ℕ) (z : ℤ) :
    (progress f a b i j z).source = (f z).source := by simp [progress]; split <;> rfl

@[simp] theorem progress_candidate (f : ℤ → Cell) (a b : ℤ) (i j : ℕ) (z : ℤ) :
    (progress f a b i j z).candidate = (f z).candidate := by simp [progress]; split <;> rfl

@[simp] theorem progress_zero (f : ℤ → Cell) (a b : ℤ) : progress f a b 0 0 = f := by
  funext z
  simp [progress]

end MindFormal.A595Paper
