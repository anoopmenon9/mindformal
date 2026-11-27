import MindFormal.Run.A595Paper.History

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open A595Paper
attribute [local instance] Classical.decEq Classical.propDecidable

/-- An actual next native V extends the actual received paper by its one
literal command. Earlier labels are extracted from this same schedule. -/
theorem native_paper_step {Γ : Type*} {N : ℕ}
    {g v : ℝ → Fin N → ℝ} {H p : ℝ} (s : NativeSchedule g v H p)
    (initial : Tape Γ) (decode : Fin N → Command Γ)
    (k : ℕ) (a : ℝ) (i : Fin N)
    (hevent : (s.search (k+1)).event=some (a,i)) :
    historyState initial decode (nativePrefixHistory s (k+2))=
      receive decode (historyState initial decode (nativePrefixHistory s (k+1)))
        (.inl i) := by
  let ev (j : ℕ) := ((s.search j).event).getD (a,i)
  have hex (j : ℕ) (hj : j ≤ k+1) : (s.search j).event=some (ev j) := by
    cases hh : (s.search j).event with
    | none =>
      have hn := native_terminal_after s j (k+1) hj hh
      rw [hevent] at hn
      contradiction
    | some q => simp only [ev,hh,Option.getD_some]
  have heq : ev (k+1)=(a,i) := Option.some.inj ((hex (k+1) le_rfl).symm.trans hevent)
  rw [historyState_prefix s (k+2) (fun j ↦ (ev j.val).2) (fun j ↦ (ev j.val).1)
      (fun j ↦ hex j.val (by have := j.isLt; omega)) initial decode,
    historyState_prefix s (k+1) (fun j ↦ (ev j.val).2) (fun j ↦ (ev j.val).1)
      (fun j ↦ hex j.val (by have := j.isLt; omega)) initial decode,
    labelsState_succ]
  change receive decode
    (labelsState initial decode (fun j : Fin (k+1) ↦ .inl (ev j.val).2))
    (.inl (ev (k+1)).2)=_
  rw [heq]

end
end MindFormal.A695LogicPaper.PrivatePaper
