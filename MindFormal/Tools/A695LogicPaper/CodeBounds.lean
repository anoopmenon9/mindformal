import MindFormal.Tools.A695LogicPaper.CodeExecution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.GenericPaper
open BooleanArithmetic

def instructionBound (g : Instruction) : ℕ := max g.1 (max g.2.1 g.2.2)

def codeBound : List Instruction → ℕ
  | [] => 0
  | g::gs => max (instructionBound g) (codeBound gs)

theorem codeBound_mem (gs : List Instruction) (g : Instruction) (hg : g∈gs) :
    g.1≤codeBound gs ∧ g.2.1≤codeBound gs ∧ g.2.2≤codeBound gs := by
  induction gs with
  | nil => simp at hg
  | cons a gs ih =>
    rcases List.mem_cons.mp hg with he | ht
    · subst g
      exact ⟨(le_max_left _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · obtain ⟨hx,hy,hz⟩ := ih ht
      exact ⟨hx.trans (le_max_right _ _),hy.trans (le_max_right _ _),hz.trans (le_max_right _ _)⟩

/-- The finite register bound is computed from the literal gate list.
No upper-address certificate or successful execution is an input. -/
def program (gs : List Instruction) : Program where
  registers := codeBound gs+1
  positive := by omega
  code := gs
  bounded := fun g hg ↦ by
    obtain ⟨hx,hy,hz⟩ := codeBound_mem gs g hg
    exact ⟨by omega,by omega,by omega⟩

end MindFormal.A695LogicPaper.GenericPaper
