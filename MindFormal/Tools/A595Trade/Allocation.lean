import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
set_option linter.style.header false

/-! Finite unit-capacity allocations, their strict rank potential, and the
maximum amount of rank available. Ranks are numbered from zero; translating
them all by one leaves every deficit and transfer increment unchanged. -/

namespace MindFormal.A595Trade
open scoped BigOperators
open Finset

def top (N K : ℕ) : Finset ℕ := Ico (N - K) N

def potential (h : Finset ℕ) : ℕ := ∑ i ∈ h, i

def deficit (N K : ℕ) (h : Finset ℕ) : ℕ := potential (top N K) - potential h

def transfer (h : Finset ℕ) (s b : ℕ) : Finset ℕ := insert b (h.erase s)

theorem top_card {N K : ℕ} (hK : K ≤ N) : (top N K).card = K := by
  simp [top, Nat.sub_sub_self hK]

theorem transfer_card {h : Finset ℕ} {s b : ℕ} (hs : s ∈ h) (hb : b ∉ h) :
    (transfer h s b).card = h.card := by
  have hp := Finset.card_pos.mpr ⟨s, hs⟩
  simp only [transfer, Finset.card_insert_of_notMem (fun hi ↦ hb (mem_of_mem_erase hi)),
    Finset.card_erase_of_mem hs]
  omega

theorem transfer_potential {h : Finset ℕ} {s b : ℕ} (hs : s ∈ h) (hb : b ∉ h) :
    potential (transfer h s b) + s = potential h + b := by
  have he := Finset.sum_erase_add h (fun i : ℕ ↦ i) hs
  unfold potential transfer
  rw [Finset.sum_insert (fun hi ↦ hb (mem_of_mem_erase hi))]
  omega

theorem transfer_improves {h : Finset ℕ} {s b : ℕ}
    (hs : s ∈ h) (hb : b ∉ h) (hsb : s < b) :
    potential h < potential (transfer h s b) := by
  have := transfer_potential hs hb
  omega

theorem separated_sum_le {s t : Finset ℕ} (hc : s.card = t.card) (cut : ℕ)
    (hs : ∀ i ∈ s \ t, i ≤ cut) (ht : ∀ i ∈ t \ s, cut ≤ i) :
    potential s ≤ potential t := by
  have hcard : (s \ t).card = (t \ s).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm t s, hc]
  have hleft : (∑ i ∈ s \ t, i) ≤ (s \ t).card * cut := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      Finset.sum_le_card_nsmul (s \ t) (fun i : ℕ ↦ i) cut hs
  have hright : (t \ s).card * cut ≤ ∑ i ∈ t \ s, i := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      Finset.card_nsmul_le_sum (t \ s) (fun i : ℕ ↦ i) cut ht
  have splitSum (a b : Finset ℕ) :
      (∑ i ∈ a \ b, i) + (∑ i ∈ a ∩ b, i) = ∑ i ∈ a, i := by
    rw [← Finset.sum_union (by
      simp only [Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_inter]
      aesop)]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsumS := splitSum s t
  have hsumT := splitSum t s
  rw [Finset.inter_comm t s] at hsumT
  rw [hcard] at hleft
  unfold potential
  omega

theorem potential_le_top {N K : ℕ} {h : Finset ℕ} (hK : K ≤ N)
    (hc : h.card = K) (hr : h ⊆ range N) : potential h ≤ potential (top N K) := by
  apply separated_sum_le (hc.trans (top_card hK).symm) (N - K)
  · intro i hi
    have hiN := mem_range.mp (hr (mem_sdiff.mp hi).1)
    have hiT := (mem_sdiff.mp hi).2
    simp only [top, mem_Ico, not_and] at hiT
    omega
  · intro i hi
    exact (mem_Ico.mp (mem_sdiff.mp hi).1).1

theorem bottom_le_potential {K : ℕ} {h : Finset ℕ} (hc : h.card = K) :
    potential (range K) ≤ potential h := by
  apply separated_sum_le (by simpa using hc.symm) K
  · intro i hi
    exact (mem_range.mp (mem_sdiff.mp hi).1).le
  · intro i hi
    exact Nat.le_of_not_lt (by simpa using (mem_sdiff.mp hi).2)

theorem top_bottom_gap {N K : ℕ} (hK : K ≤ N) :
    potential (top N K) = potential (range K) + K * (N - K) := by
  have hsum : (∑ i ∈ Ico (N-K) N, i) = ∑ i ∈ range K, (i + (N-K)) := by
    simpa [Nat.sub_add_cancel hK, add_comm K (N-K), add_comm (N-K)] using
      (Finset.sum_Ico_add (fun i : ℕ ↦ i) 0 K (N-K)).symm
  simpa [potential, top, Finset.sum_add_distrib, mul_comm] using hsum

theorem deficit_bound {N K : ℕ} {h : Finset ℕ} (hK : K ≤ N) (hc : h.card = K) :
    deficit N K h ≤ K * (N - K) := by
  have := bottom_le_potential hc
  have := top_bottom_gap hK
  unfold deficit
  omega

theorem missing_pair {N K : ℕ} {h : Finset ℕ} (hK : K ≤ N)
    (hc : h.card = K) (hr : h ⊆ range N) (hne : h ≠ top N K) :
    ∃ s ∈ h, ∃ b ∈ top N K, s ∉ top N K ∧ b ∉ h ∧ s < b := by
  have hnsub : ¬ h ⊆ top N K := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hc, top_card hK]))
  obtain ⟨s, hs, hst⟩ := Finset.not_subset.mp hnsub
  have ht : ¬ top N K ⊆ h := by
    intro ht
    exact hne (Finset.eq_of_subset_of_card_le ht (by rw [hc, top_card hK])).symm
  obtain ⟨b, hb, hbh⟩ := Finset.not_subset.mp ht
  refine ⟨s, hs, b, hb, hst, hbh, ?_⟩
  have hsN := mem_range.mp (hr hs)
  have hbN := mem_Ico.mp hb
  simp only [top, mem_Ico, not_and] at hst
  omega

theorem deficit_zero_iff {N K : ℕ} {h : Finset ℕ} (hK : K ≤ N)
    (hc : h.card = K) (hr : h ⊆ range N) : deficit N K h = 0 ↔ h = top N K := by
  constructor
  · intro hz
    by_contra hn
    obtain ⟨s, hs, b, hb, _, hbh, hsb⟩ := missing_pair hK hc hr hn
    have hcard := transfer_card hs hbh
    have hvalid : transfer h s b ⊆ range N := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_range.mpr (mem_Ico.mp hb).2
      · exact hr (mem_of_mem_erase hi)
    have ht := potential_le_top hK (hcard.trans hc) hvalid
    have hi := transfer_improves hs hbh hsb
    unfold deficit at hz
    omega
  · rintro rfl
    exact Nat.sub_self _

theorem improving_transfer_deficit {N K : ℕ} {h : Finset ℕ} {s b : ℕ}
    (hK : K ≤ N) (hc : h.card = K) (hr : h ⊆ range N)
    (hs : s ∈ h) (hb : b ∉ h) (hbN : b < N) (hsb : s < b) :
    deficit N K (transfer h s b) + (b-s) = deficit N K h := by
  have hr' : transfer h s b ⊆ range N := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_range.mpr hbN
    · exact hr (mem_of_mem_erase hi)
  have ht := potential_le_top hK hc hr
  have ht' := potential_le_top hK ((transfer_card hs hb).trans hc) hr'
  have he := transfer_potential hs hb
  unfold deficit
  omega

end MindFormal.A595Trade
