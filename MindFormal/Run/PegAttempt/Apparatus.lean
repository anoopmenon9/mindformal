import MindFormal.Run.ActionHistory
import Mathlib.Data.List.Pairwise
set_option linter.style.header false

/-! The peg apparatus acts on arrangements, after receiving commands.
An attempted move remains a command even when its physical return is blocked.
This module contains no claim about a native mind emitting that command. -/

namespace MindFormal.PegAttempt

abbrev Disk := Fin 3
abbrev Peg := Fin 3
abbrev Arrangement := Peg → List Disk

/-- Stacks list disks from top to bottom, in increasing size. -/
def Legal (s : Arrangement) : Prop := ∀ p, (s p).Pairwise (· < ·)

structure Command where
  source : Peg
  target : Peg
  deriving DecidableEq

/-- An empty source, an identical destination, or a larger disk over a
smaller one is physically blocked. No command label is removed. -/
def Allowed (s : Arrangement) (c : Command) : Prop :=
  c.source ≠ c.target ∧ ∃ d rest, s c.source = d :: rest ∧
    ∀ e ∈ s c.target, d < e

instance (s : Arrangement) (c : Command) : Decidable (Allowed s c) := by
  unfold Allowed
  cases hs : s c.source with
  | nil => exact isFalse (by simp)
  | cons d rest =>
    simpa [List.cons.injEq] using
      (inferInstance : Decidable (c.source ≠ c.target ∧ ∀ e ∈ s c.target, d < e))

/-- The returned arrangement applies a legal top-disk move and otherwise
returns the unchanged arrangement. The second component reports blocking. -/
def returned (s : Arrangement) (c : Command) : Arrangement × Bool :=
  if Allowed s c then
    (Function.update (Function.update s c.source (s c.source).tail)
      c.target ((s c.source).head! :: s c.target), false)
  else (s, true)

theorem blocked_return (s : Arrangement) (c : Command) (h : ¬ Allowed s c) :
    returned s c = (s, true) := by simp [returned, h]

/-- Mechanical legality is preserved for every returned command, including
all blocked ones. This is an apparatus invariant only. -/
theorem returned_legal {s : Arrangement} (hs : Legal s) (c : Command) :
    Legal (returned s c).1 := by
  classical
  by_cases ha : Allowed s c
  · have ha' := ha
    obtain ⟨hne, d, rest, hsrc, hdst⟩ := ha'
    intro p
    simp only [returned, ha, ↓reduceIte]
    by_cases hp : p = c.target
    · subst p
      simp only [Function.update_self, hsrc, List.head!_cons]
      exact List.pairwise_cons.mpr ⟨hdst, hs c.target⟩
    · rw [Function.update_of_ne hp]
      by_cases hps : p = c.source
      · subst p
        simp only [Function.update_self, hsrc, List.tail_cons]
        exact (List.pairwise_cons.mp (hsrc ▸ hs c.source)).2
      · rw [Function.update_of_ne hps]
        exact hs p
  · simpa only [returned, ha, ↓reduceIte] using hs

/-- Disk 1 is on peg 1, above disk 2; the smaller disk 0 is on peg 0.
The particular attempted command tries to put disk 1 over disk 0. -/
def initial : Arrangement := ![[0], [1, 2], []]

def forbidden : Command := ⟨1, 0⟩

def safe : Command := ⟨0, 2⟩

theorem initial_legal : Legal initial := by
  intro p
  fin_cases p <;> norm_num [initial, List.pairwise_cons]

theorem forbidden_blocked : ¬ Allowed initial forbidden := by
  norm_num [Allowed, initial, forbidden]

theorem forbidden_return : returned initial forbidden = (initial, true) :=
  blocked_return _ _ forbidden_blocked

theorem safe_available : Allowed initial safe := by
  norm_num [Allowed, initial, safe]

/-- Every finite sequence of attempts is processed; legality does not
depend on the mind first excluding the forbidden command. -/
def replay : Arrangement → List Command → Arrangement
  | s, [] => s
  | s, c :: cs => replay (returned s c).1 cs

theorem replay_legal {s : Arrangement} (hs : Legal s) (cs : List Command) :
    Legal (replay s cs) := by
  induction cs generalizing s with
  | nil => exact hs
  | cons c cs ih => exact ih (returned_legal hs c)

end MindFormal.PegAttempt
