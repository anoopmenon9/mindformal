import MindFormal.Tools.A595Trade.Blocks
import MindFormal.Tools.A595Trade.Clearing
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

theorem missing_zero_iff {target h : Finset ℕ} (hc : h.card = target.card) :
    missing target h = 0 ↔ h = target := by
  constructor
  · intro hz
    have hs : target ⊆ h := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
    exact (eq_of_subset_of_card_le hs hc.le).symm
  · rintro rfl
    simp [missing]

inductive DirectRoute (target : Finset ℕ) : Finset ℕ → List (ℕ × ℕ) → Prop
  | done : DirectRoute target target []
  | step {h : Finset ℕ} {s b : ℕ} {xs : List (ℕ × ℕ)}
      (hs : s ∈ h) (hst : s ∉ target) (hb : b ∉ h) (hbt : b ∈ target)
      (tail : DirectRoute target (transfer h s b) xs) : DirectRoute target h ((s,b)::xs)

theorem directRoute_length {target h : Finset ℕ} {xs : List (ℕ × ℕ)}
    (hr : DirectRoute target h xs) : xs.length = missing target h := by
  induction hr with
  | done => simp [missing]
  | step hs hst hb hbt tail ih =>
    simpa only [List.length_cons, ih] using missing_transfer hst hb hbt

theorem shortest_reallocation (target h : Finset ℕ) (hc : h.card = target.card) :
    ∃ xs, DirectRoute target h xs ∧ xs.length = missing target h := by
  suffices ∀ n, ∀ h : Finset ℕ, h.card = target.card → missing target h = n →
      ∃ xs, DirectRoute target h xs from by
    obtain ⟨xs,hx⟩ := this _ h hc rfl
    exact ⟨xs,hx,directRoute_length hx⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h hc hn
    by_cases he : h = target
    · subst h
      exact ⟨[],.done⟩
    · have hns : ¬ target ⊆ h := fun hs ↦ he (eq_of_subset_of_card_le hs hc.le).symm
      have hnt : ¬ h ⊆ target := fun hs ↦ he (eq_of_subset_of_card_le hs hc.ge)
      obtain ⟨b,hbt,hbh⟩ := Finset.not_subset.mp hns
      obtain ⟨s,hsh,hst⟩ := Finset.not_subset.mp hnt
      have hd := missing_transfer hst hbh hbt
      have hc' := (transfer_card hsh hbh).trans hc
      obtain ⟨xs,hx⟩ := ih (missing target (transfer h s b)) (by omega)
        (transfer h s b) hc' rfl
      exact ⟨(s,b)::xs,.step hsh hst hbh hbt hx⟩

/-- Any physical sequence of unit transfers, including indirect resales. -/
inductive UnitRoute : Finset ℕ → List (ℕ × ℕ) → Finset ℕ → Prop
  | done (h) : UnitRoute h [] h
  | step {h final : Finset ℕ} {s b : ℕ} {xs : List (ℕ × ℕ)}
      (hs : s ∈ h) (hb : b ∉ h) (tail : UnitRoute (transfer h s b) xs final) :
      UnitRoute h ((s,b)::xs) final

theorem unitRoute_quantity_bound {target h final : Finset ℕ} {xs : List (ℕ × ℕ)}
    (hr : UnitRoute h xs final) : missing target h ≤ xs.length + missing target final := by
  induction hr with
  | done => simp
  | @step h final s b xs hs hb tail ih =>
    have hd := missing_transfer_le_one target h s b
    simp only [List.length_cons]
    omega

theorem minimum_reallocation {target h : Finset ℕ} {xs : List (ℕ × ℕ)}
    (hr : UnitRoute h xs target) : missing target h ≤ xs.length := by
  simpa [missing] using
    unitRoute_quantity_bound (target := target) hr

theorem quantity_sweeps {N K : ℕ} {h : ℕ → Finset ℕ}
    (hv : ∀ m, (h m).card = K)
    (hstep : ∀ m, h m ≠ top N K →
      missing (top N K) (h (m + 1)) + 1 ≤ missing (top N K) (h m))
    (hstay : ∀ m, h m = top N K → h (m + 1) = top N K) (hK : K ≤ N) :
    h (missing (top N K) (h 0)) = top N K := by
  let Q := missing (top N K) (h 0)
  have hb (m : ℕ) : h m = top N K ∨ missing (top N K) (h m) + m ≤ Q := by
    induction m with
    | zero => exact Or.inr (by simp [Q])
    | succ m ih =>
      rcases ih with ht | hi
      · exact Or.inl (hstay m ht)
      · by_cases ht : h m = top N K
        · exact Or.inl (hstay m ht)
        · exact Or.inr (by have := hstep m ht; omega)
  rcases hb Q with ht | ht
  · exact ht
  · apply (missing_zero_iff ((hv Q).trans (top_card hK).symm)).mp
    omega

end
end MindFormal.A595Trade
