import MindFormal.Example.A705SupportPrograms.SharedFormReadsRetained
import MindFormal.Example.A617PaperConsumers.FormationWordTables

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's battery on its event: every one of the forty-five native word histories reads its
table — the last letter for the naive and rehearsed preparations, both letters for the retained
one, nothing for the empty word — on one event of failure below `3.493·10⁻¹⁴`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
open A617PaperConsumers.Formation (Word readTime letter wordVerdict)

/-- One run's read at its word's read time is its table entry. -/
theorem form_read {G : PhysicalGlobalData 6 2 Unit Unit} {stage : Fin 3} {w : Word} (F : FormRun G stage w)
    (i : Fin 2) : (1 / 20 ≤ G.x (readTime w) (letter i)) ↔ wordVerdict stage w i = true := by
  unfold wordVerdict
  by_cases hk : w.1.val = 0
  · rw [dite_eq_left hk]
    have hlt : G.x (readTime w) (letter i) < 1 / 20 := by
      rcases (show stage = 0 ∨ stage = 1 ∨ stage = 2 by omega) with rfl | rfl | rfl
      · exact (naive_reads G F).1 hk i
      · exact (retained_reads G F).1 hk i
      · exact (rehearsed_reads G F).1 hk i
    constructor
    · intro h; linarith
    · intro h; cases h
  · rw [dite_eq_right hk]
    rcases (show stage = 0 ∨ stage = 1 ∨ stage = 2 by omega) with rfl | rfl | rfl
    · rw [ite_eq_right (by decide), decide_eq_true_iff]
      have h := (naive_reads G F).2 hk i
      constructor
      · intro hx; by_contra hc; linarith [h.2 (fun e ↦ hc e.symm)]
      · intro hc; exact h.1 hc.symm
    · rw [ite_eq_left rfl]
      exact ⟨fun _ ↦ rfl, fun _ ↦ (retained_reads G F).2 hk i⟩
    · rw [ite_eq_right (by decide), decide_eq_true_iff]
      have h := (rehearsed_reads G F).2 hk i
      constructor
      · intro hx; by_contra hc; linarith [h.2 (fun e ↦ hc e.symm)]
      · intro hc; exact h.1 hc.symm

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)

/-- Each native word history's event. -/
theorem history_event (stage : Fin 3) (w : Word) :
    ∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ < 3493 / 10 ^ 17 ∧
      ∀ ω ∈ good, ∀ i : Fin 2, (1 / 20 ≤ ((formationExperiment B hB stage w).supportHistory ω).x (readTime w) (letter i) ↔
        wordVerdict stage w i = true) := by
  obtain ⟨good, hm, hp, hg⟩ := form_event B hB stage w
  exact ⟨good, hm, hp, fun ω hω i ↦ form_read (hg ω hω) i⟩

end
end MindFormal.A705SupportPrograms.Shared
