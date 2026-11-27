import Mathlib

set_option linter.style.header false

/-! The finite semantic instrument is fixed independently of any physical
history. These lemmas specify all its words and meanings, without assigning
an acquired relation or an awareness verdict. -/
namespace MindFormal.A652Semantic
noncomputable section
open scoped BigOperators

abbrev Port := Bool × Bool
abbrev Word := (k : Fin 4) × (Fin k.val → Port)

def Word.list (w : Word) : List Port := List.ofFn w.2

theorem word_count : Fintype.card Word = 85 := by
  norm_num [Word, Fintype.card_sigma, Fintype.card_fun, Fin.sum_univ_succ]

theorem word_length (w : Word) : w.list.length ≤ 3 := by
  simp only [Word.list, List.length_ofFn]
  omega

theorem every_word (w : List Port) (hw : w.length ≤ 3) :
    ∃ v : Word, v.list = w := by
  exact ⟨⟨⟨w.length, by omega⟩, w.get⟩, List.ofFn_get w⟩

def closure (S : Set Port) : Set Port := {i | ∃ j ∈ S, j.1 = i.1}

/-- The two worlds are disjoint and exhaustive events; the second Boolean
is a second physical description of the same event. -/
def denotes (world : Bool) (p : Port) : Prop := world = p.1

def entails (S : Set Port) (i : Port) : Prop :=
  ∀ world, (∀ j ∈ S, denotes world j) → denotes world i

theorem entails_iff_closure (S : Set Port) (i : Port) :
    entails S i ↔ i ∈ closure S := by
  constructor
  · intro h
    by_contra hn
    have hmissing : ∀ j ∈ S, j.1 ≠ i.1 := by
      intro j hj he
      exact hn ⟨j, hj, he⟩
    have hf := h (!i.1) (fun j hj ↦ by
      have hj' := hmissing j hj
      unfold denotes
      cases hi : i.1 <;> cases hji : j.1 <;> simp_all)
    unfold denotes at hf
    cases hi : i.1 <;> simp_all
  · rintro ⟨j, hj, he⟩ world hw
    exact (hw j hj).trans he

theorem closure_empty : closure ∅ = ∅ := by
  ext i
  simp [closure]

theorem closure_singleton (p : Port) :
    closure {p} = {i | i.1 = p.1} := by
  ext i
  simp [closure, eq_comm]

theorem closure_inconsistent (a b : Port) (hab : a.1 ≠ b.1) :
    closure {a, b} = Set.univ := by
  ext i
  simp only [closure, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases ha : a.1 = i.1
  · exact ⟨a, by simp, ha⟩
  · refine ⟨b, by simp, ?_⟩
    cases hai : a.1 <;> cases hbi : b.1 <;> cases hii : i.1 <;> simp_all

theorem closure_extensive (S : Set Port) : S ⊆ closure S :=
  fun i hi ↦ ⟨i, hi, rfl⟩

theorem closure_monotone : Monotone closure := by
  rintro S U h i ⟨j, hj, he⟩
  exact ⟨j, h hj, he⟩

theorem closure_idempotent (S : Set Port) : closure (closure S) = closure S := by
  ext i
  constructor
  · rintro ⟨j, ⟨k, hk, he⟩, hj⟩
    exact ⟨k, hk, he.trans hj⟩
  · intro hi
    exact closure_extensive (closure S) hi

theorem no_empty_atom (i : Port) : ¬ entails ∅ i := by
  rw [entails_iff_closure, closure_empty]
  exact id

theorem singleton_descriptions (p : Port) :
    {i | entails {p} i} = {(p.1, false), (p.1, true)} := by
  ext ⟨g, d⟩
  rw [Set.mem_ofPred_eq, entails_iff_closure, closure_singleton]
  cases g <;> cases d <;> cases hp : p.1 <;> simp_all

theorem inconsistent_all (a b : Port) (hab : a.1 ≠ b.1) :
    ∀ i, entails {a, b} i := by
  intro i
  rw [entails_iff_closure, closure_inconsistent a b hab]
  exact Set.mem_univ _

end
end MindFormal.A652Semantic
