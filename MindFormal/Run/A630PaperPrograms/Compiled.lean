import MindFormal.Tools.A630PaperPrograms.EncodedPrograms
import MindFormal.Tools.A595Paper.HaltedPaper
import MindFormal.Run.A595Paper.CompiledControl

set_option linter.style.header false
set_option maxRecDepth 10000

namespace MindFormal.A630PaperPrograms
open A595Paper

abbrev ProgramGlyph := Glyph NorState Cell
noncomputable instance programGlyphFintype : Fintype ProgramGlyph := Fintype.ofFinite ProgramGlyph

def programPaper (test : Test) : Tape ProgramGlyph :=
  ⟨fun z ↦ (paperCells ((layout test).data initialMemory) none none none z, .blank), 3⟩
def programStart : Command ProgramGlyph := .write 1 ({atom := .bank}, .ready .findInstruction)
def programTable : View ProgramGlyph → Command ProgramGlyph := localTable norTable
def finalData (test : Test) : ℤ → Atom :=
  (layout test).data ((layout test).memoryAt initialMemory (gateCount test))

theorem program_initialization (test : Test) :
    (programPaper test).apply programStart =
      (norConfig ((layout test).data initialMemory) none none none 3 .findInstruction).pack := by
  apply tape_ext
  · funext z
    by_cases hz : z = 3
    · subst z
      simp [programPaper, programStart, Tape.apply, Configuration.pack, paperCells, markedAt,
        ((layout test).bank_unique initialMemory 3).2 rfl]
    · simp [programPaper, programStart, Tape.apply, Configuration.pack, hz]
  · rfl

theorem compiled_program (test : Test) :
    ∃ m, m + 3 ≤ primitiveCap test ∧
      LocalRun programTable ((programPaper test).apply programStart) m
        (norConfig (reportData (finalData test) (evaluate test)) none none none 1 .halt).pack ∧
      LocalRun programTable ((programPaper test).apply programStart) (m + 1)
        (doneTape (norConfig (reportData (finalData test) (evaluate test))
          none none none 1 .halt)) := by
  have hG : 0 < gateCount test := by cases test <;> decide
  obtain ⟨n, bit, hn, hb, run⟩ :=
    complete_layout (layout test) hG initialMemory (operands_ready test)
  have he : bit = evaluate test := by
    rw [layout_address_out, show 2 + (gateCount test - 1) = gateCount test + 1 by omega,
      final_memory] at hb
    exact (Option.some.inj hb).symm
  subst bit
  obtain ⟨m, _, hm, localRun⟩ := compile_run norTable run
  let data := (layout test).data ((layout test).memoryAt initialMemory (gateCount test))
  have halt := compile_halt norTable
    (norConfig (reportData data (evaluate test)) none none none 1 .halt) rfl
  refine ⟨m, ?_, ?_, ?_⟩
  · unfold primitiveCap
    simp only [Nat.mul_assoc] at hn ⊢
    have hs : 0 < (gateCount test + 2) * (tapeSpan test + 1)^3 := by positivity
    omega
  · rw [program_initialization]
    exact localRun
  · rw [program_initialization]
    exact localRun.append halt

def reportDeadline (test : Test) : ℕ := primitiveCap test - 1
theorem cap_positive (test : Test) : 2 < primitiveCap test := by
  unfold primitiveCap; have : 0 < (gateCount test + 2) * (tapeSpan test + 1)^3 := by positivity
  simp only [Nat.mul_assoc]
  omega
theorem reportDeadline_pos (test : Test) : 0 < reportDeadline test := by
  unfold reportDeadline; have := cap_positive test; omega
theorem deadline_plus_one (test : Test) : reportDeadline test + 1 = primitiveCap test := by
  unfold reportDeadline; have := cap_positive test; omega

theorem controlled_program_done (test : Test) (k : ℕ) (hk : primitiveCap test - 2 ≤ k) :
    controlledTape (programPaper test) programStart programTable k =
      doneTape (norConfig (reportData (finalData test) (evaluate test))
        none none none 1 .halt) := by
  obtain ⟨m, hm, _, run⟩ := compiled_program test
  have hmk : m + 1 ≤ k := by omega
  rw [controlledTape_iterate, ← Nat.add_sub_of_le hmk, localIterate_add, run.iterate]
  exact localIterate_done _ _

theorem controlled_program_view (test : Test) :
    (controlledTape (programPaper test) programStart programTable
      (reportDeadline test - 1)).view = doneView (evaluate test) := by
  have hd := controlled_program_done test (reportDeadline test - 1)
    (by unfold reportDeadline; omega)
  rw [hd, canonical_done_view]

end MindFormal.A630PaperPrograms
