import MindFormal.Example.A695LearningValue.FormationOutcomes

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators ENat
attribute [local instance] Classical.decEq Classical.propDecidable

/-- First passing recurrence, with infinity when no whole battery passes. -/
def formationCount (D : PhysicalGlobalData 4 2 Unit Unit) : ℕ∞ :=
  if h : ∃ m, battery D m then ((Nat.find h+1 : ℕ) : ℕ∞) else ⊤

theorem count_le_iff (D : PhysicalGlobalData 4 2 Unit Unit) (K : ℕ) :
    formationCount D ≤ K ↔ formedBy D K := by
  unfold formationCount
  split_ifs with h
  · rw [ENat.natCast_le_natCast]
    constructor
    · intro hk
      exact ⟨Nat.find h,by omega,Nat.find_spec h⟩
    · rintro ⟨m,hm,hb⟩
      have hn := Nat.find_min' h hb
      omega
  · constructor
    · intro hk
      simp at hk
    · rintro ⟨m,hm,hb⟩
      exact False.elim (h ⟨m,hb⟩)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem count_cutoff_measurable (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (K : ℕ) :
    MeasurableSet {ω | formationCount (global G hG ω) ≤ K} := by
  simpa only [count_le_iff] using formedBy_measurable G hG K

theorem count_both_positive (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (K : ℕ) (hK : 1 ≤ K) :
    0 < G.μ {ω | formationCount (global G hG ω) ≤ K} ∧
    0 < G.μ {ω | K < formationCount (global G hG ω)} := by
  simpa only [not_le.symm,count_le_iff] using And.intro (positive_both G hG K hK).1
    (positive_both G hG K hK).2.1

/-- No deterministic statistic of the common stream and native records can
provide a finite almost-sure formation cutoff for this fixed instance. -/
theorem no_finite_guarantee (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (K : ℕ) :
    ¬(∀ᵐ ω ∂G.μ, formationCount (global G hG ω) ≤ K) := by
  intro h
  have hn : G.μ {ω | ¬formationCount (global G hG ω) ≤ K}=0 := ae_iff.mp h
  obtain ⟨fail,hm,hp,hfail⟩ := failing_event G hG K
  have hs : fail ⊆ {ω | ¬formationCount (global G hG ω) ≤ K} := by
    intro ω hω
    change ¬formationCount (global G hG ω) ≤ K
    rw [count_le_iff]
    exact (hfail ω hω).2.2.2
  have hh : G.μ fail ≤ G.μ {ω | ¬formationCount (global G hG ω) ≤ K} :=
    measure_mono hs
  rw [hn] at hh
  exact (not_lt_of_ge hh) hp

end
end MindFormal.A695LearningValue.Formation
