import MindFormal.Tools.A595Paper.InstructionAdvance

set_option linter.style.header false

namespace MindFormal.A595Paper

def reportData (data : ℤ → Atom) (bit : Bool) : ℤ → Atom :=
  Function.update (Function.update (Function.update data 2 .blank) 1 (.bit bit)) 0 .report

theorem clean_data_step (data : ℤ → Atom) (h : ℤ) (q next : NorState) (atom : Atom)
    (right : Bool) :
    (norConfig data none none none h q).step next {atom := atom} right =
      norConfig (Function.update data h atom) none none none (h + direction right) next := by
  have hc : ({atom := atom} : Cell) = {(paperCells data none none none h) with atom := atom} := by
    simp [paperCells, markedAt]
  simp only [norConfig, Configuration.step, hc, paperCells_write_data]

theorem report_three_writes (data : ℤ → Atom) (bit : Bool) :
    MachineRun norTable (norConfig data none none none 2 (.answerTail bit)) 3
      (norConfig (reportData data bit) none none none 1 .halt) := by
  have first := MachineRun.single (δ := norTable) (q := .answerBit bit)
    (s := {atom := .blank}) (right := false)
    (c := norConfig data none none none 2 (.answerTail bit)) rfl
  have second := MachineRun.single (δ := norTable) (q := .answerKind)
    (s := {atom := .bit bit}) (right := false)
    (c := norConfig (Function.update data 2 .blank) none none none 1 (.answerBit bit)) rfl
  have third := MachineRun.single (δ := norTable) (q := .halt)
    (s := {atom := .report}) (right := true)
    (c := norConfig (Function.update (Function.update data 2 .blank) 1 (.bit bit))
      none none none 0 .answerKind) rfl
  simp only [clean_data_step, direction, Bool.false_eq_true, ↓reduceIte,
    Int.reduceAdd, zero_add] at first second third
  exact (first.append second).append third

theorem format_report (data : ℤ → Atom) (bit : Bool) (h : ℤ) (hh : 3 ≤ h)
    (hbank : ∀ z, data z = .bank ↔ z = 3) :
    MachineRun norTable (norConfig data none none none h (.answerBank bit))
      ((h - 3).toNat + 4) (norConfig (reportData data bit) none none none 1 .halt) := by
  have hd : ((h - 3).toNat : ℤ) = h - 3 := Int.toNat_of_nonneg (by omega)
  have run := scan_left norTable (paperCells data none none none) h (.answerBank bit)
    (h - 3).toNat (by
      intro k hk
      have hc : data (h - k) ≠ .bank := by
        intro he
        have := (hbank _).1 he
        omega
      simp only [norTable, paperCells_atom, hc, ↓reduceIte])
  have he : h - ((h - 3).toNat : ℤ) = 3 := by omega
  rw [he] at run
  have last : MachineRun norTable (norConfig data none none none 3 (.answerBank bit)) 1
      (norConfig data none none none 2 (.answerTail bit)) := by
    have hs := MachineRun.single (δ := norTable) (q := .answerTail bit)
      (s := paperCells data none none none 3) (right := false)
      (c := norConfig data none none none 3 (.answerBank bit))
      (by simp only [norTable, paperCells_atom, (hbank 3).2 rfl, ↓reduceIte])
    simpa [norConfig, step_same_data, direction] using hs
  simpa only [Nat.add_assoc] using (run.append last).append (report_three_writes data bit)

def reportView (bit : Bool) : View (Glyph NorState Cell) := fun i ↦
  if i = 0 then ({atom := .report}, .blank)
  else if i = 1 then ({atom := .bit bit}, .ready .halt)
  else ({atom := .blank}, .blank)

theorem canonical_report_view (data : ℤ → Atom) (bit : Bool) :
    (norConfig (reportData data bit) none none none 1 .halt).pack.view = reportView bit := by
  funext i
  fin_cases i <;>
    simp [reportView, reportData, Configuration.pack, Tape.view, offset,
      paperCells, markedAt]

theorem report_bit_distinct : reportView false ≠ reportView true := by
  intro he
  have hc := congrFun he 1
  simp [reportView] at hc

end MindFormal.A595Paper
