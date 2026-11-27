import MindFormal.Tools.A595Paper.ReportFormat

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem write_center_id (s : Tape (Glyph NorState Cell)) :
    s.apply (.write 1 (s.view 1)) = s := by
  apply tape_ext
  · simp [Tape.apply, Tape.view, Function.update_eq_self]
  · rfl

theorem done_absorbing (c : Configuration NorState Cell) :
    (doneTape c).apply (localTable norTable (doneTape c).view) = doneTape c := by
  have hc : localTable norTable (doneTape c).view = .write 1 ((doneTape c).view 1) := by
    simp [localTable, doneTape, decorate, Tape.view]
  rw [hc, write_center_id]

theorem localIterate_done (c : Configuration NorState Cell) (n : ℕ) :
    localIterate (localTable norTable) n (doneTape c) = doneTape c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [localIterate, done_absorbing, ih]

def doneView (bit : Bool) : View (Glyph NorState Cell) := fun i ↦
  if i = 0 then ({atom := .report}, .blank)
  else if i = 1 then ({atom := .bit bit}, .done)
  else ({atom := .blank}, .blank)

theorem canonical_done_view (data : ℤ → Atom) (bit : Bool) :
    (doneTape (norConfig (reportData data bit) none none none 1 .halt)).view = doneView bit := by
  funext i
  fin_cases i <;>
    simp [doneView, doneTape, decorate, reportData, Tape.view, offset, paperCells, markedAt]

theorem report_views_separate (left right : Bool) (h : left ≠ right) :
    reportView left ≠ reportView right ∧ reportView left ≠ doneView right ∧
      doneView left ≠ reportView right ∧ doneView left ≠ doneView right := by
  have hr (u v : View (Glyph NorState Cell)) (hc : (u 1).1.atom ≠ (v 1).1.atom) : u ≠ v := by
    intro he
    exact hc (congrArg (fun w : View (Glyph NorState Cell) ↦ (w 1).1.atom) he)
  refine ⟨hr _ _ ?_, hr _ _ ?_, hr _ _ ?_, hr _ _ ?_⟩ <;>
    simp [reportView, doneView, h]

end MindFormal.A595Paper
