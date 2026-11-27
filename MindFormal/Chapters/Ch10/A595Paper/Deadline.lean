import MindFormal.Chapters.Ch10.A595Paper.CompiledProgram
import MindFormal.Chapters.Ch10.A595Paper.Simulation

set_option linter.style.header false
set_option maxRecDepth 10000

namespace MindFormal.A595Paper
noncomputable section
open Logic.L82.Paper

/-- The common final native act occurs at this integer time. Including
the initialization at zero, the run contains exactly `primitiveCap` acts. -/
def reportDeadline : ℕ := primitiveCap - 1

theorem reportDeadline_pos : 0 < reportDeadline := by
  rw [reportDeadline, primitive_cap_exact]
  norm_num

theorem deadline_plus_one : reportDeadline + 1 = primitiveCap := by
  unfold reportDeadline
  have := cap_positive
  omega

theorem controlled_program_done (query profile k : ℕ) (hk : primitiveCap - 2 ≤ k) :
    ∃ data, controlledTape (programPaper query profile) programStart programTable k =
      doneTape (norConfig (reportData data (evaluate query profile)) none none none 1 .halt) := by
  obtain ⟨m, data, hm, _, run⟩ := compiled_program query profile
  have hmk : m + 1 ≤ k := by omega
  refine ⟨data, ?_⟩
  rw [controlledTape_iterate, ← Nat.add_sub_of_le hmk, localIterate_add, run.iterate]
  exact localIterate_done _ _

theorem controlled_program_view (query profile : ℕ) :
    (controlledTape (programPaper query profile) programStart programTable
      (reportDeadline - 1)).view = doneView (evaluate query profile) := by
  obtain ⟨data, hd⟩ := controlled_program_done query profile (reportDeadline - 1)
    (by unfold reportDeadline; omega)
  rw [hd, canonical_done_view]

/-- A fixed awareness instrument at alpha .2; it inspects one named
recognition content, never the paper or the reference Boolean evaluator. -/
def answerRead (G : PhysicalGlobalData (viewCount PaperGlyph + 4) 2 Unit Unit) : Prop :=
  (1 / 5 : ℝ) ≤ G.x reportDeadline (viewPort (doneView true))

theorem final_report_read
    (G : PhysicalGlobalData (viewCount PaperGlyph + 4) 2 Unit Unit) (query profile : ℕ)
    (h : ReportRead G ((reportDeadline - 1 : ℕ) + 1 : ℝ)
      (viewPort (controlledTape (programPaper query profile) programStart programTable
        (reportDeadline - 1)).view)) :
    answerRead G ↔ evaluate query profile = true := by
  have ht : ((reportDeadline - 1 : ℕ) : ℝ) + 1 = reportDeadline := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr reportDeadline_pos.ne')
  rw [controlled_program_view, ht] at h
  cases hb : evaluate query profile
  · have hn : viewPort (doneView true) ≠ viewPort (doneView false) := by
      intro he
      exact (report_views_separate true false (by decide)).2.2.2
        (viewPort_injective he)
    simp only [hb] at h
    exact ⟨fun ha ↦ False.elim (h.2 _ hn ha), fun he ↦ Bool.noConfusion he⟩
  · simp only [hb] at h
    exact ⟨fun _ ↦ rfl, fun _ ↦ h.1⟩

end
end MindFormal.A595Paper
