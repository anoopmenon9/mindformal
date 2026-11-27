import MindFormal.Chapters.Ch10.A595Paper.Deadline

set_option linter.style.header false
set_option maxRecDepth 10000

namespace MindFormal.A595Paper
noncomputable section
open Set MeasureTheory
open Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def queryExperiment
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) (query profile : ℕ) :=
  paperExperiment ground complete (primitiveCap : ℝ≥0) v
    (programPaper query profile) programStart programTable

/-- The entire serial computation uses the native action record and its
strict-past paper fold. Its last read is the fixed alpha .2 instrument. -/
def ProgramTrace
    (G : PhysicalGlobalData (viewCount PaperGlyph + 4) 2 Unit Unit) (query profile : ℕ) : Prop :=
  (∀ k ≤ reportDeadline, ((G.native primitiveCap false).search k).event =
    some ((k : ℝ), controlledLabel (programPaper query profile) programStart programTable k)) ∧
  (∀ k ≤ reportDeadline, historyState (programPaper query profile)
    (portCommand programStart programTable)
    (nativePrefixHistory (G.native primitiveCap false) (k + 1)) =
      controlledTape (programPaper query profile) programStart programTable k) ∧
  (answerRead G ↔ evaluate query profile = true)

theorem query_event
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) (query profile : ℕ) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (1 / 51200 : ℝ) ≤ ground.μ.real good ∧
      ∀ ω ∈ good, ProgramTrace
        ((queryExperiment ground complete v query profile).supportHistory ω) query profile := by
  have hH : (reportDeadline : ℝ≥0) + 1 ≤ (primitiveCap : ℝ≥0) := by
    exact_mod_cast deadline_plus_one.le
  obtain ⟨good, hm, hp, hg⟩ := native_local_event ground complete primitiveCap v
    (programPaper query profile) programStart programTable reportDeadline hH
  refine ⟨good, hm, ?_, ?_⟩
  · have hJ : (0 : ℝ) < primitiveCap := by exact_mod_cast cap_positive
    have hc : (reportDeadline : ℝ) ≤ primitiveCap := by
      exact_mod_cast (show reportDeadline ≤ primitiveCap by have := deadline_plus_one; omega)
    have hdiv : (reportDeadline : ℝ) / (51200 * primitiveCap) ≤ 1 / 51200 := by
      calc
        _ ≤ (primitiveCap : ℝ) / (51200 * primitiveCap) :=
          div_le_div_of_nonneg_right hc (by positivity)
        _ = _ := by field_simp
    linarith
  · intro ω hω
    obtain ⟨acts, reads, paper⟩ := hg ω hω
    exact ⟨acts, paper, final_report_read _ query profile
      (reads (reportDeadline - 1) (Nat.sub_lt reportDeadline_pos (by decide)))⟩

def nativeAnswer
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values)
    (query profile : ℕ) (ω : Ω) : Bool :=
  decide (answerRead ((queryExperiment ground complete v query profile).supportHistory ω))

theorem trace_answer
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values)
    (query profile : ℕ) (ω : Ω)
    (h : ProgramTrace ((queryExperiment ground complete v query profile).supportHistory ω)
      query profile) :
    nativeAnswer ground complete v query profile ω = evaluate query profile := by
  unfold nativeAnswer
  rw [h.2.2]
  simp

theorem native_query_error
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) (query profile : ℕ) :
    ground.μ.real {ω | nativeAnswer ground complete v query profile ω ≠
      evaluate query profile} ≤ 1 / 51200 := by
  let := ground.probability
  obtain ⟨good, hm, hp, hg⟩ := query_event ground complete v query profile
  have hs : {ω | nativeAnswer ground complete v query profile ω ≠ evaluate query profile}
      ⊆ goodᶜ := by
    intro ω hω hgood
    exact hω (trace_answer ground complete v query profile ω (hg ω hgood))
  have hc := probReal_add_probReal_compl (μ := ground.μ) hm
  have hb := measureReal_mono (μ := ground.μ) hs
  linarith

end
end MindFormal.A595Paper
