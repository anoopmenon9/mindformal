import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- The inspection order, preparation value and aspiration are independent
data. Indices have inspection order; contents have their native tie priority. -/
structure DeclaredMenu (N : ℕ) where
  order : Fin N ≃ Fin N
  value : Fin N → ℝ
  aspiration : Fin N → ℝ

def DeclaredMenu.acceptable {N : ℕ} (D : DeclaredMenu N) : Finset (Fin N) :=
  Finset.univ.filter fun m ↦ D.aspiration m ≤ D.value (D.order m)

def DeclaredMenu.first {N : ℕ} (D : DeclaredMenu N) : Option (Fin N) :=
  if h : D.acceptable.Nonempty then some (D.order (D.acceptable.min' h)) else none

/-- A maximizer uses the same declared value on the same complete menu.
The no-acceptance satisficer has no maximizing label. -/
def DeclaredMenu.Optimizes {N : ℕ} (D : DeclaredMenu N) (choice : Option (Fin N)) : Prop :=
  ∃ i, choice = some i ∧ ∀ j, D.value j ≤ D.value i

theorem DeclaredMenu.first_eq_some_iff {N : ℕ} (D : DeclaredMenu N) (m : Fin N) :
    D.first = some (D.order m) ↔
      D.aspiration m ≤ D.value (D.order m) ∧
        ∀ k < m, D.value (D.order k) < D.aspiration k := by
  classical
  unfold DeclaredMenu.first
  by_cases h : D.acceptable.Nonempty
  · rw [dite_eq_left h, Option.some.injEq, D.order.injective.eq_iff]
    constructor
    · intro hm
      have hmem := Finset.min'_mem D.acceptable h
      rw [hm] at hmem
      refine ⟨(Finset.mem_filter.mp hmem).2, fun k hkm ↦ ?_⟩
      by_contra hn
      have hk : k ∈ D.acceptable := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hn⟩
      exact (not_le_of_gt hkm) (hm ▸ Finset.min'_le D.acceptable k hk)
    · rintro ⟨hm, he⟩
      apply le_antisymm (Finset.min'_le D.acceptable m
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
      by_contra hn
      have hk := (Finset.mem_filter.mp (Finset.min'_mem D.acceptable h)).2
      exact (he _ (lt_of_not_ge hn)).not_ge hk
  · rw [dite_eq_right h]
    constructor
    · intro hh; cases hh
    · rintro ⟨hm, _⟩
      exact False.elim (h ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)

theorem DeclaredMenu.first_eq_none_iff {N : ℕ} (D : DeclaredMenu N) :
    D.first = none ↔ ∀ m, D.value (D.order m) < D.aspiration m := by
  classical
  unfold DeclaredMenu.first
  split_ifs with h
  · constructor
    · intro hh; cases hh
    · intro he
      obtain ⟨m, hm⟩ := h
      exact False.elim ((he m).not_ge (Finset.mem_filter.mp hm).2)
  · simp only [true_iff]
    intro m
    by_contra hn
    exact h ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hn⟩⟩

theorem benchmark_agreement {N : ℕ} (D : DeclaredMenu N) (m : Fin N)
    (hm : D.aspiration m ≤ D.value (D.order m))
    (earlier : ∀ k < m, D.value (D.order k) < D.aspiration k) :
    D.Optimizes D.first ↔ ∀ j, D.value j ≤ D.value (D.order m) := by
  rw [(D.first_eq_some_iff m).mpr ⟨hm, earlier⟩]
  simp [DeclaredMenu.Optimizes]

theorem benchmark_difference {N : ℕ} (D : DeclaredMenu N) (m k : Fin N)
    (hm : D.aspiration m ≤ D.value (D.order m))
    (earlier : ∀ j < m, D.value (D.order j) < D.aspiration j)
    (later : m < k) (better : D.value (D.order m) < D.value (D.order k)) :
    D.first = some (D.order m) ∧ ¬D.Optimizes D.first ∧ m ≠ k := by
  refine ⟨(D.first_eq_some_iff m).mpr ⟨hm, earlier⟩, ?_, ne_of_lt later⟩
  rw [benchmark_agreement D m hm earlier]
  exact fun h ↦ better.not_ge (h (D.order k))

end
end MindFormal.A630MenuSearch
