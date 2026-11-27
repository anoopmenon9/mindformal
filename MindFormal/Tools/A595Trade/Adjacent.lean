import MindFormal.Tools.A595Trade.Quantities
set_option linter.style.header false

namespace MindFormal.A595Trade
open Finset
inductive AdjacentRoute (N K : ℕ) : Finset ℕ → List ℕ → Prop
  | done : AdjacentRoute N K (top N K) []
  | step {h : Finset ℕ} {j : ℕ} {xs : List ℕ}
      (hs : j ∈ h) (hb : j+1 ∉ h) (hN : j+1 < N)
      (tail : AdjacentRoute N K (transfer h j (j+1)) xs) : AdjacentRoute N K h (j::xs)

theorem adjacent_route {N K : ℕ} (hK : K ≤ N) (h : Finset ℕ)
    (hc : h.card = K) (hr : h ⊆ range N) :
    ∃ xs, AdjacentRoute N K h xs ∧ xs.length = deficit N K h := by
  classical
  suffices ∀ d, ∀ h : Finset ℕ, h.card = K → h ⊆ range N → deficit N K h = d →
      ∃ xs, AdjacentRoute N K h xs ∧ xs.length = d from this _ h hc hr rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro h hc hr hd
    by_cases ht : h = top N K
    · subst h
      refine ⟨[], .done, ?_⟩
      simpa [deficit] using hd
    · obtain ⟨j,hjN,hjs,hjb⟩ := adjacent_missing_pair hK hc hr ht
      have hdrop := adjacent_deficit_exact hK hc hr hjs hjb hjN
      have hv : transfer h j (j+1) ⊆ range N := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_range.mpr hjN
        · exact hr (mem_of_mem_erase hi)
      obtain ⟨xs,hxs,hlen⟩ := ih _ (by omega) _ (transfer_card hjs hjb |>.trans hc) hv rfl
      exact ⟨j::xs, .step hjs hjb hjN hxs, by simp only [List.length_cons, hlen]; omega⟩
end MindFormal.A595Trade
