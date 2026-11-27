import MindFormal.Run.A630PaperPrograms.Compiled
import MindFormal.Chapters.Ch10.A595Paper.Template
import MindFormal.Chapters.Ch11.A630PaperPrograms.Certificates

set_option linter.style.header false
set_option maxRecDepth 10000

namespace MindFormal.A630PaperPrograms
noncomputable section
open Set MeasureTheory A595Paper
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

def testExperiment
    (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values) (test : Test) :=
  paperExperiment ground complete (primitiveCap test : ℝ≥0) v
    (programPaper test) programStart programTable

def answerRead (test : Test)
    (G : PhysicalGlobalData (viewCount ProgramGlyph + 4) 2 Unit Unit) : Prop :=
  (1 / 5 : ℝ) ≤ G.x (reportDeadline test) (viewPort (doneView true))

def actualPaper (test : Test)
    (G : PhysicalGlobalData (viewCount ProgramGlyph + 4) 2 Unit Unit) (k : ℕ) :
    Tape ProgramGlyph :=
  historyState (programPaper test) (portCommand programStart programTable)
    (nativePrefixHistory (G.native (primitiveCap test) false) (k + 1))

def NativeTest (test : Test)
    (G : PhysicalGlobalData (viewCount ProgramGlyph + 4) 2 Unit Unit) : Prop :=
  (∀ k ≤ reportDeadline test, ((G.native (primitiveCap test) false).search k).event =
    some ((k : ℝ), controlledLabel (programPaper test) programStart programTable k)) ∧
  (∀ k ≤ reportDeadline test, actualPaper test G k =
    controlledTape (programPaper test) programStart programTable k) ∧
  (answerRead test G ↔ evaluate test = true) ∧
  (∀ r < registerCount test,
    ((actualPaper test G (reportDeadline test)).cells ((layout test).reg r + r + 1)).1.atom =
      registerAtom ((finalRegisters test)[r]?))

theorem final_report_read (test : Test)
    (G : PhysicalGlobalData (viewCount ProgramGlyph + 4) 2 Unit Unit)
    (h : ReportRead G ((reportDeadline test - 1 : ℕ) + 1 : ℝ)
      (viewPort (controlledTape (programPaper test) programStart programTable
        (reportDeadline test - 1)).view)) :
    answerRead test G ↔ evaluate test = true := by
  have ht : ((reportDeadline test - 1 : ℕ) : ℝ) + 1 = reportDeadline test := by
    exact_mod_cast Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr (reportDeadline_pos test).ne')
  rw [controlled_program_view, ht] at h
  cases hb : evaluate test
  · have hn : viewPort (doneView true) ≠ viewPort (doneView false) := by
      intro he
      exact (report_views_separate true false (by decide)).2.2.2 (viewPort_injective he)
    simp only [hb] at h
    exact ⟨fun ha ↦ False.elim (h.2 _ hn ha), fun he ↦ Bool.noConfusion he⟩
  · simp only [hb] at h
    exact ⟨fun _ ↦ rfl, fun _ ↦ h.1⟩

theorem final_bank (test : Test) (r : ℕ) (hr : r < registerCount test) :
    ((controlledTape (programPaper test) programStart programTable
      (reportDeadline test)).cells ((layout test).reg r + r + 1)).1.atom =
      registerAtom ((finalRegisters test)[r]?) := by
  rw [controlled_program_done test _ (by unfold reportDeadline; omega)]
  have hpos : 4 ≤ (layout test).reg r := by
    cases test
    all_goals dsimp [layout, MP.fixedLayout, MT.fixedLayout, Control.fixedLayout,
      MP.fixedReg, MT.fixedReg, Control.fixedReg]; omega
  have h0 : (layout test).reg r + (r : ℤ) + 1 ≠ 0 := by omega
  have h1 : (layout test).reg r + (r : ℤ) + 1 ≠ 1 := by omega
  have h2 : (layout test).reg r + (r : ℤ) + 1 ≠ 2 := by omega
  simp only [doneTape, decorate, paperCells, reportData,
    Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]
  exact encoded_registers test r hr

theorem native_test_event
    (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values) (test : Test) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (reportDeadline test : ℝ) / (51200 * Logic.L82.Paper.primitiveCap) ≤
        ground.μ.real good ∧
      ∀ ω ∈ good, NativeTest test ((testExperiment ground complete v test).supportHistory ω) := by
  have hH : (reportDeadline test : ℝ≥0) + 1 ≤ (primitiveCap test : ℝ≥0) := by
    exact_mod_cast (deadline_plus_one test).le
  obtain ⟨good, hm, hp, hg⟩ := native_local_event ground complete (primitiveCap test) v
    (programPaper test) programStart programTable (reportDeadline test) hH
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω
  obtain ⟨acts, reads, paper⟩ := hg ω hω
  refine ⟨acts, paper, final_report_read test _
    (reads (reportDeadline test - 1) (Nat.sub_lt (reportDeadline_pos test) (by decide))), ?_⟩
  intro r hr
  rw [show actualPaper test ((testExperiment ground complete v test).supportHistory ω)
    (reportDeadline test) = _ from paper _ le_rfl]
  exact final_bank test r hr

def nativeAnswer
    (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values) (test : Test) (ω : Ω) : Bool :=
  decide (answerRead test ((testExperiment ground complete v test).supportHistory ω))

theorem native_test_error
    (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values) (test : Test) :
    ground.μ.real {ω | nativeAnswer ground complete v test ω ≠ evaluate test} ≤
      (reportDeadline test : ℝ) / (51200 * Logic.L82.Paper.primitiveCap) := by
  let := ground.probability
  obtain ⟨good, hm, hp, hg⟩ := native_test_event ground complete v test
  have hs : {ω | nativeAnswer ground complete v test ω ≠ evaluate test} ⊆ goodᶜ := by
    intro ω hn hgood
    apply hn
    unfold nativeAnswer
    rw [(hg ω hgood).2.2.1]
    simp
  have hc := probReal_add_probReal_compl (μ := ground.μ) hm
  have hb := measureReal_mono (μ := ground.μ) hs
  linarith

/-- 25.13.1. P: the three unpruned finite interpreted Boolean programs,
literal unary initial paper containing only two zero constants, and the
one installed admitted sensory/motor family on original Brownian ground.
H: complete finite original-ground continuation, as printed for operation
certificates; arbitrary finite initial values. C: the native run generates
00,01,10,11 by its six-NOR counter, checks every flag and retains all
valuation/flag/temporary registers on actual persistent paper, and gives
the canonical alpha .2 report. The positive-probability complete certificate
and its full finite primitive bill are constructed. Neither enumeration,
successful native commands nor an enclosure is a caller input. The finite
semantic interpretation is declared; this proves no acquisition of syntax. -/
theorem prepared_valuation_event
    (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values) (test : Test) :
    computedValuations test = [(false, false), (false, true), (true, false), (true, true)] ∧
    computedFlags test = (computedValuations test).map (fun a ↦ flag test a.1 a.2) ∧
    (∃ good : Set Ω, MeasurableSet good ∧
      1 - (reportDeadline test : ℝ) / (51200 * Logic.L82.Paper.primitiveCap) ≤
        ground.μ.real good ∧
      ∀ ω ∈ good, NativeTest test ((testExperiment ground complete v test).supportHistory ω)) :=
  ⟨native_counter_data test, counter_matches_meaning test, native_test_event ground complete v test⟩

/-- 25.13.2. P/H: the same actual native paper implementation, for MP,
MT or the positive-consequent control (p implies q),q implies not-p.
C: the exhaustive flags prove MP and MT and find the 11 counterexample to
the control; the unpruned complete native program reports that semantic
verdict with the full counted error allowance. Counter, access, intermediate
copies, accumulation and final format are all executed, with II/III and
both native clocks continuing. A wrong represented valuation domain would
not establish an external semantic consequence. -/
theorem prepared_boolean_programs
    (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values) :
    entails .mp ∧ entails .mt ∧ ¬ entails .control ∧
    (∀ test, evaluate test = decide (entails test)) ∧
    (∀ test, ground.μ.real {ω | nativeAnswer ground complete v test ω ≠ decide (entails test)} ≤
      (reportDeadline test : ℝ) / (51200 * Logic.L82.Paper.primitiveCap)) := by
  have hv (test : Test) : evaluate test = decide (entails test) := by
    cases test <;> decide +kernel
  exact ⟨meaning_table.1, meaning_table.2.1, meaning_table.2.2, hv,
    fun test ↦ by rw [← hv test]; exact native_test_error ground complete v test⟩

/-- 25.13.4. P: the represented four Boolean assignments and declared
MP/control conclusions. H: only one conditional truth-value observation.
C: the same true conditional at 00 occurs in a valid MP problem and an
invalid control problem, whose 11 row is an actual counterexample. Thus no
decoder of that conditional bit alone can decide represented consequence
on these problems. A full interpreted search contains additional evidence. -/
@[clause "25.13" 4]
theorem result_25_13_4_L635 :
    implication false false = true ∧ entails .mp ∧ ¬ entails .control ∧
    flag .control true true = true ∧
    ¬ ∃ decoder : Bool → Bool,
      decoder (implication false false) = decide (entails .mp) ∧
      decoder (implication false false) = decide (entails .control) := by
  refine ⟨rfl, meaning_table.1, meaning_table.2.2, rfl, ?_⟩
  rintro ⟨decoder, hmp, hc⟩
  have ht : decide (entails .mp) = true := by decide +kernel
  have hf : decide (entails .control) = false := by decide +kernel
  rw [ht] at hmp
  rw [hf] at hc
  exact Bool.noConfusion (hmp.symm.trans hc)

end
end MindFormal.A630PaperPrograms
