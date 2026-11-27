import MindFormal.Tools.A617Judgment.EpisodeSchedule
import Mathlib.MeasureTheory.Function.Floor
set_option linter.style.header false

/-! Measurable eventual values of finite-state approximations. This is
used to recover the chronological world from its past clock counts. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory Filter Set
variable {I Ω : Type*}

def eventualValue (initial : I) (f : ℕ → I) : I := by
  classical
  exact if h : ∃ i, ∀ᶠ n in atTop, f n = i then h.choose else initial

theorem eventualValue_of_eventually (initial : I) (f : ℕ → I) {i : I}
    (hi : ∀ᶠ n in atTop, f n = i) : eventualValue initial f = i := by
  have hh : ∃ j, ∀ᶠ n in atTop, f n = j := ⟨i,hi⟩
  simp only [eventualValue,dite_eq_left hh]
  obtain ⟨n,hn,hni⟩ := (hh.choose_spec.and hi).exists
  exact hn.symm.trans hni

theorem eventualValue_eq_iff (initial : I) (f : ℕ → I) (i : I) :
    eventualValue initial f = i ↔ (∀ᶠ n in atTop, f n = i) ∨
      ((¬∃ j, ∀ᶠ n in atTop, f n = j) ∧ initial = i) := by
  by_cases hh : ∃ j, ∀ᶠ n in atTop, f n = j
  · constructor
    · intro h
      left
      have he : eventualValue initial f = hh.choose :=
        eventualValue_of_eventually initial f hh.choose_spec
      rw [he] at h
      exact hh.choose_spec.mono fun _ hn ↦ hn.trans h
    · rintro (hi | ⟨hno,_⟩)
      · exact eventualValue_of_eventually initial f hi
      · exact (hno hh).elim
  · simp only [eventualValue,dite_eq_right hh]
    constructor
    · intro h
      exact Or.inr ⟨hh,h⟩
    · rintro (hi | ⟨_,hi⟩)
      · exact (hh ⟨i,hi⟩).elim
      · exact hi

variable [MeasurableSpace Ω] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]

omit [Countable I] in
theorem measurableSet_eventually_constant (f : ℕ → Ω → I) (hf : ∀ n, Measurable (f n))
    (i : I) : MeasurableSet {ω | ∀ᶠ n in atTop, f n ω = i} := by
  simp only [Filter.eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ : N ≤ n ↦ hf n (measurableSet_singleton i)

theorem measurable_eventualValue (initial : I) (f : ℕ → Ω → I)
    (hf : ∀ n, Measurable (f n)) : Measurable (fun ω ↦ eventualValue initial (fun n ↦ f n ω)) := by
  apply measurable_to_countable'
  intro i
  have hs := measurableSet_eventually_constant f hf
  have hn : MeasurableSet {ω | ¬∃ j, ∀ᶠ n in atTop, f n ω = j} := by
    change MeasurableSet ({ω | ∃ j, ∀ᶠ n in atTop, f n ω = j}ᶜ)
    rw [Set.ofPred_exists]
    exact (MeasurableSet.iUnion hs).compl
  have he : (fun ω ↦ eventualValue initial (fun n ↦ f n ω)) ⁻¹' {i} =
      {ω | ∀ᶠ n in atTop, f n ω = i} ∪
      {ω | (¬∃ j, ∀ᶠ n in atTop, f n ω = j) ∧ initial = i} := by
    ext ω
    exact eventualValue_eq_iff initial _ i
  rw [he]
  apply (hs i).union
  by_cases hi : initial = i
  · simpa only [hi,and_true] using hn
  · simp only [hi,and_false,Set.ofPred_false,MeasurableSet.empty]

end
end MindFormal.A617Judgment.Episodes
