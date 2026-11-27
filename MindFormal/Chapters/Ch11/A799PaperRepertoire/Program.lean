import MindFormal.Chapters.Ch11.A799PaperRepertoire.Run
import MindFormal.Tools.A799PaperRepertoire.Count
import MindFormal.Chapters.Ch10.A595Paper.CompiledProgram

set_option linter.style.header false

/-! A serial evaluation of any represented NOR program by the installed CR0
member: the counted local run of `Count` is executed by the mind's own native
acts on the same continuing run, from the prepared start through every
address search, NOR write, instruction advance, output search, report and
completion, with the report content aware at the completion act. -/
namespace MindFormal.A799PaperRepertoire
noncomputable section
open Set MeasureTheory Logic.L82.Paper A595Paper A630PaperPrograms
open A695LogicPaper.GenericPaper A695LogicPaper.BooleanArithmetic
open scoped NNReal

variable (σ : ℝ) (hσ : 0 < σ)

theorem native_program {Ω : Type*} [MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount (Glyph NorState Cell) + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount (Glyph NorState Cell) + 4) → PageFamily.Values)
    (P : Program) (mem : Memory) (hcode : 0 < P.code.length)
    (din dout : ℕ) (hd : 1 ≤ din + dout) :
    ∃ scans acts bit,
      run P.code mem (P.address (P.code.length - 1) 2) = bit ∧
      scans ≤ 100 * (P.code.length + 2) *
        (printedSpan P.registers P.code.length din dout + 1) ^ 3 ∧
      5 * scans ≤ acts ∧ acts ≤ 6 * scans ∧
      acts + 2 ≤ operationCap P.code.length (printedSpan P.registers P.code.length din dout) ∧
      MachineRun norTable
        (norConfig (P.description.data (some ∘ mem)) none none none 3 .findInstruction) scans
        (norConfig (reportData (P.description.data (some ∘ run P.code mem)) bit)
          none none none 1 .halt) ∧
      ∀ H : ℝ≥0, ((acts + 1 : ℕ) : ℝ≥0) + 1 ≤ H →
        ∃ good : Set Ω, MeasurableSet good ∧
          (1 - blockPrice (viewCount (Glyph NorState Cell) + 4)
            (preparedRowRadius (viewCount (Glyph NorState Cell))) σ) ^ (acts + 1) ≤
              ground.μ.real good ∧
          ∀ ω ∈ good,
            BlockRecord ((NoiseChoice.paperExperiment σ hσ ground complete H v
              (programPaper P mem) programStart programTable).supportHistory ω)
              H (programPaper P mem) programStart programTable (acts + 1) ∧
            controlledTape (programPaper P mem) programStart programTable (acts + 1) =
              doneTape (norConfig (reportData (P.description.data (some ∘ run P.code mem)) bit)
                none none none 1 .halt) ∧
            ReportRead ((NoiseChoice.paperExperiment σ hσ ground complete H v
              (programPaper P mem) programStart programTable).supportHistory ω)
              ((acts : ℝ) + 1) (viewPort (reportView bit)) := by
  obtain ⟨scans, acts, bit, hs, hml, hmu, hcap, hb, hrun, hhalt, hdone⟩ :=
    program_count P mem hcode
  obtain ⟨hs', hcap'⟩ := cap_at_printed P din dout hd hs hcap
  refine ⟨scans, acts, bit, hb, hs', hml, hmu, hcap', hrun, ?_⟩
  intro H hH
  obtain ⟨good, hm, hp, hg⟩ := native_event σ hσ ground complete H v (programPaper P mem)
    programStart programTable (acts + 1) hH
  have hct := controlledTape_of_run (programPaper P mem) programStart programTable hhalt
  have hcd := controlledTape_of_run (programPaper P mem) programStart programTable hdone
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨(hg ω hω).2, hcd, ?_⟩⟩
  have hr := (hg ω hω).2.2.2.2.2.1 acts (by omega)
  rw [hct, canonical_report_view] at hr
  exact hr

end
end MindFormal.A799PaperRepertoire
