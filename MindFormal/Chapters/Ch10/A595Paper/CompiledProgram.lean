import MindFormal.Chapters.Ch10.A595Paper.ProgramSemantics
import MindFormal.Tools.A595Paper.HaltedPaper
import MindFormal.Run.A595Paper.CompiledControl
import MindFormal.Chapters.Ch10.L82.ProgramBill

set_option linter.style.header false

namespace MindFormal.A595Paper
open Logic.L82.Paper

abbrev PaperGlyph := Glyph NorState Cell

/-- Keep the finite port alphabet abstract: constructing it does not
enumerate its (very large) Cartesian cube during kernel type checking. -/
noncomputable instance paperGlyphFintype : Fintype PaperGlyph := Fintype.ofFinite PaperGlyph

def programPaper (query profile : ℕ) : Tape PaperGlyph :=
  ⟨fun z ↦ (paperCells (fixedData (initialMemory query profile)) none none none z, .blank), 3⟩

def programStart : Command PaperGlyph := .write 1 ({atom := .bank}, .ready .findInstruction)

def programTable : View PaperGlyph → Command PaperGlyph := localTable norTable

theorem program_initialization (query profile : ℕ) :
    (programPaper query profile).apply programStart =
      (norConfig (fixedData (initialMemory query profile))
        none none none 3 .findInstruction).pack := by
  apply tape_ext
  · funext z
    by_cases hz : z = 3
    · subst z
      simp [programPaper, programStart, Tape.apply, Configuration.pack, paperCells, markedAt,
        (fixedData_bank (initialMemory query profile) 3).2 rfl]
    · simp [programPaper, programStart, Tape.apply, Configuration.pack, hz]
  · rfl

set_option maxRecDepth 10000 in
theorem compiled_program (query profile : ℕ) :
    ∃ m data, m + 3 ≤ primitiveCap ∧
      LocalRun programTable ((programPaper query profile).apply programStart) m
        (norConfig (reportData data (evaluate query profile)) none none none 1 .halt).pack ∧
      LocalRun programTable ((programPaper query profile).apply programStart) (m + 1)
        (doneTape (norConfig (reportData data (evaluate query profile))
          none none none 1 .halt)) := by
  obtain ⟨n, bit, hn, hb, run⟩ := fixedLayout.complete_program (initialMemory query profile)
    (fixed_operands_ready query profile)
  have he : bit = evaluate query profile := by
    rw [fixed_output_address, fixed_final_memory] at hb
    exact (Option.some.inj hb).symm
  subst bit
  obtain ⟨m, _, hm, localRun⟩ := compile_run norTable run
  let data := fixedLayout.data (fixedLayout.memoryAt (initialMemory query profile) 197)
  have halt := compile_halt norTable (norConfig (reportData data (evaluate query profile))
    none none none 1 .halt) rfl
  refine ⟨m, data, ?_, ?_, ?_⟩
  · norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow] at hn
    rw [primitive_cap_exact]
    omega
  · rw [program_initialization]
    exact localRun
  · rw [program_initialization]
    exact localRun.append halt

end MindFormal.A595Paper
