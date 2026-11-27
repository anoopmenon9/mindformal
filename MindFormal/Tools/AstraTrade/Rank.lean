import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
set_option linter.style.header false

/-! Finite unit-capacity holdings, in increasing reference-rank order.
The order is an analyst's enumeration; it is never passed to the world.
The sum bounds below give the exact available rank budget without requiring
quasilinear preferences or numerical values to remain constant. -/

namespace MindFormal.AstraTrade
open scoped BigOperators

def rankSum {N : ℕ} (s : Finset (Fin N)) : ℕ := ∑ i ∈ s, i.val

def rankBase (K : ℕ) : ℕ := ∑ i : Fin K, i.val

private theorem mono_gap {K N : ℕ} (f : Fin K → Fin N) (hf : StrictMono f)
    (i j : ℕ) (hj : j < K) (hij : i ≤ j) :
    (f ⟨i, lt_of_le_of_lt hij hj⟩).val + (j - i) ≤ (f ⟨j, hj⟩).val := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hj' : j < K := by omega
    have hi := ih hj'
    have hs := hf (show (⟨j, hj'⟩ : Fin K) < ⟨j + 1, hj⟩ from by simp)
    change (f ⟨j, hj'⟩).val < (f ⟨j + 1, hj⟩).val at hs
    omega

theorem rank_bounds {N : ℕ} (s : Finset (Fin N)) :
    rankBase s.card ≤ rankSum s ∧
      rankSum s ≤ rankBase s.card + s.card * (N - s.card) := by
  let f := s.orderEmbOfFin rfl
  have he : rankSum s = ∑ i : Fin s.card, (f i).val := by
    calc
      rankSum s = ∑ i ∈ Finset.univ.image f, i.val :=
        congrArg rankSum (s.image_orderEmbOfFin_univ rfl).symm
      _ = _ := Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)
  have hb (i : Fin s.card) : i.val ≤ (f i).val ∧
      (f i).val ≤ N - s.card + i.val := by
    have hl := mono_gap f f.strictMono 0 i.val i.isLt (Nat.zero_le _)
    have hK : 0 < s.card := Nat.zero_lt_of_lt i.isLt
    have hu := mono_gap f f.strictMono i.val (s.card - 1) (by omega) (by omega)
    simp only [Fin.eta] at hl hu
    have hn := (f ⟨s.card - 1, by omega⟩).isLt
    have hc : s.card ≤ N := by simpa using s.card_le_univ
    constructor <;> omega
  rw [he]
  refine ⟨Finset.sum_le_sum (fun i _ ↦ (hb i).1), ?_⟩
  calc
    (∑ i : Fin s.card, (f i).val) ≤ ∑ i : Fin s.card, (N - s.card + i.val) :=
      Finset.sum_le_sum (fun i _ ↦ (hb i).2)
    _ = rankBase s.card + s.card * (N - s.card) := by
      simp [Finset.sum_add_distrib, rankBase, Nat.add_comm]

def replaceOwner {N : ℕ} (h : Finset (Fin N)) (s b : Fin N) : Finset (Fin N) :=
  insert b (h.erase s)

theorem replace_card {N : ℕ} {h : Finset (Fin N)} {s b : Fin N}
    (hs : s ∈ h) (hb : b ∉ h) : (replaceOwner h s b).card = h.card := by
  have hn : b ∉ h.erase s := fun hm ↦ hb (Finset.mem_of_mem_erase hm)
  have hp : 0 < h.card := Finset.card_pos.mpr ⟨s, hs⟩
  simp [replaceOwner, hn, Finset.card_erase_of_mem hs]
  omega

theorem replace_rank {N : ℕ} {h : Finset (Fin N)} {s b : Fin N}
    (hs : s ∈ h) (hb : b ∉ h) :
    rankSum (replaceOwner h s b) + s.val = rankSum h + b.val := by
  have hn : b ∉ h.erase s := fun hm ↦ hb (Finset.mem_of_mem_erase hm)
  have he := Finset.sum_erase_add h (fun i : Fin N ↦ i.val) hs
  simp only [rankSum, replaceOwner, Finset.sum_insert hn]
  omega

theorem replace_improves {N : ℕ} {h : Finset (Fin N)} {s b : Fin N}
    (hs : s ∈ h) (hb : b ∉ h) (hlt : s < b) :
    rankSum h < rankSum (replaceOwner h s b) := by
  have he := replace_rank hs hb
  change s.val < b.val at hlt
  omega

/-- The unique upper set with K owners, equivalently the top K ranks. -/
def Top {N : ℕ} (h : Finset (Fin N)) : Prop :=
  ∀ s ∈ h, ∀ b, b ∉ h → b ≤ s

theorem not_top {N : ℕ} {h : Finset (Fin N)} (hn : ¬ Top h) :
    ∃ s ∈ h, ∃ b, b ∉ h ∧ s < b := by
  simpa only [Top, not_forall, not_le, exists_prop] using hn

theorem top_unique {N : ℕ} {h t : Finset (Fin N)}
    (hc : h.card = t.card) (hh : Top h) (ht : Top t) : h = t := by
  by_contra he
  have hn : ¬ h ⊆ t := fun hs ↦ he (Finset.eq_of_subset_of_card_le hs hc.ge)
  have hn' : ¬ t ⊆ h := fun hs ↦ he (Finset.eq_of_subset_of_card_le hs hc.le).symm
  obtain ⟨s, hs, hst⟩ := Finset.not_subset.mp hn
  obtain ⟨b, hb, hbh⟩ := Finset.not_subset.mp hn'
  have hsb := hh s hs b hbh
  have hbs := ht b hb s hst
  exact hbh ((le_antisymm hsb hbs) ▸ hs)

theorem top_of_max_rank {N : ℕ} {h : Finset (Fin N)}
    (hm : rankBase h.card + h.card * (N - h.card) ≤ rankSum h) : Top h := by
  by_contra hn
  obtain ⟨s, hs, b, hb, hsb⟩ := not_top hn
  have hu := (rank_bounds (replaceOwner h s b)).2
  rw [replace_card hs hb] at hu
  have hi := replace_improves hs hb hsb
  omega

theorem top_membership {N : ℕ} {h : Finset (Fin N)} (ht : Top h) (i : Fin N) :
    i ∈ h ↔ N - h.card ≤ i.val := by
  have hcard : h.card ≤ N := by simpa using h.card_le_univ
  constructor
  · intro hi
    have hsub : Finset.Ici i ⊆ h := by
      intro j hj
      by_contra hn
      have hji := ht i hi j hn
      have hij : i ≤ j := Finset.mem_Ici.mp hj
      exact hn ((le_antisymm hij hji) ▸ hi)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Ici] at hc
    omega
  · intro hi
    by_contra hn
    have hsub : h ⊆ Finset.Ioi i := by
      intro j hj
      have hij := ht j hj i hn
      have hne : i ≠ j := fun he ↦ hn (he ▸ hj)
      exact Finset.mem_Ioi.mpr (lt_of_le_of_ne hij hne)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at hc
    have hnN := i.isLt
    omega

end MindFormal.AstraTrade
