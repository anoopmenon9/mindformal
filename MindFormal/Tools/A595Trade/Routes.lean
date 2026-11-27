import MindFormal.Tools.A595Trade.Allocation
set_option linter.style.header false

/-! Progress accounting on arbitrary finite routes. A progress step is an
actual change of holdings by one improving bilateral transfer. Waiting steps
are allowed, including arbitrarily many meetings that execute no trade. -/

namespace MindFormal.A595Trade
open scoped BigOperators
open Finset

def Improving (N : ℕ) (h h' : Finset ℕ) : Prop :=
  ∃ s ∈ h, ∃ b, b < N ∧ b ∉ h ∧ s < b ∧ h' = transfer h s b

def Protected (N : ℕ) (h : ℕ → Finset ℕ) : Prop :=
  ∀ m, h (m+1) = h m ∨ Improving N (h m) (h (m+1))

def progressCount (h : ℕ → Finset ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ range m, if h (j+1) = h j then 0 else 1

theorem improving_card {N : ℕ} {h h' : Finset ℕ} (hi : Improving N h h') :
    h'.card = h.card := by
  obtain ⟨s, hs, b, _, hb, _, rfl⟩ := hi
  exact transfer_card hs hb

theorem improving_range {N : ℕ} {h h' : Finset ℕ} (hi : Improving N h h')
    (hr : h ⊆ range N) : h' ⊆ range N := by
  obtain ⟨s, _, b, hbN, _, _, rfl⟩ := hi
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · exact mem_range.mpr hbN
  · exact hr (mem_of_mem_erase hi)

theorem improving_deficit {N K : ℕ} {h h' : Finset ℕ} (hK : K ≤ N)
    (hc : h.card = K) (hr : h ⊆ range N) (hi : Improving N h h') :
    deficit N K h' + 1 ≤ deficit N K h := by
  obtain ⟨s, hs, b, hbN, hb, hsb, rfl⟩ := hi
  have := improving_transfer_deficit hK hc hr hs hb hbN hsb
  omega

theorem protected_valid {N K : ℕ} {h : ℕ → Finset ℕ} (hp : Protected N h)
    (hc : (h 0).card = K) (hr : h 0 ⊆ range N) (m : ℕ) :
    (h m).card = K ∧ h m ⊆ range N := by
  induction m with
  | zero => exact ⟨hc, hr⟩
  | succ m ih =>
    rcases hp m with he | hi
    · simpa only [he] using ih
    · exact ⟨(improving_card hi).trans ih.1, improving_range hi ih.2⟩

theorem protected_accounting {N K : ℕ} {h : ℕ → Finset ℕ} (hK : K ≤ N)
    (hp : Protected N h) (hc : (h 0).card = K) (hr : h 0 ⊆ range N) (m : ℕ) :
    progressCount h m + deficit N K (h m) ≤ deficit N K (h 0) := by
  induction m with
  | zero => simp [progressCount]
  | succ m ih =>
    have hv := protected_valid hp hc hr m
    rw [progressCount, Finset.sum_range_succ]
    change progressCount h m + (if h (m+1) = h m then 0 else 1) +
      deficit N K (h (m+1)) ≤ _
    rcases hp m with he | hi
    · simpa only [he, ite_true, add_zero] using ih
    · have hd := improving_deficit hK hv.1 hv.2 hi
      split_ifs <;> omega

theorem protected_transfer_bound {N K : ℕ} {h : ℕ → Finset ℕ} (hK : K ≤ N)
    (hp : Protected N h) (hc : (h 0).card = K) (hr : h 0 ⊆ range N) (m : ℕ) :
    progressCount h m ≤ deficit N K (h 0) ∧ deficit N K (h 0) ≤ K*(N-K) := by
  have := protected_accounting hK hp hc hr m
  exact ⟨by omega, deficit_bound hK hc⟩

theorem protected_completion {N K : ℕ} {h : ℕ → Finset ℕ} (hK : K ≤ N)
    (hp : Protected N h) (hc : (h 0).card = K) (hr : h 0 ⊆ range N) (m : ℕ)
    (hm : deficit N K (h 0) ≤ progressCount h m) : h m = top N K := by
  have ha := protected_accounting hK hp hc hr m
  have hv := protected_valid hp hc hr m
  exact (deficit_zero_iff hK hv.1 hv.2).mp (by omega)

theorem protected_target_stays {N K : ℕ} {h : ℕ → Finset ℕ} (hK : K ≤ N)
    (hp : Protected N h) (hc : (h 0).card = K) (hr : h 0 ⊆ range N)
    {m : ℕ} (hm : h m = top N K) : h (m+1) = top N K := by
  rcases hp m with he | hi
  · exact he.trans hm
  · have hv := protected_valid hp hc hr m
    have hd := improving_deficit hK hv.1 hv.2 hi
    simp only [hm, deficit, Nat.sub_self] at hd
    omega

theorem protected_sweeps {N K : ℕ} {h : ℕ → Finset ℕ} (hK : K ≤ N)
    (hp : Protected N h) (hc : (h 0).card = K) (hr : h 0 ⊆ range N)
    (coverage : ∀ m, h m ≠ top N K → h (m + 1) ≠ h m) :
    h (deficit N K (h 0)) = top N K := by
  have step (m : ℕ) : deficit N K (h m) ≤ deficit N K (h 0) - m := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      by_cases ht : h m = top N K
      · rw [protected_target_stays hK hp hc hr ht]
        simp [deficit]
      · have hn := coverage m ht
        have hi := (hp m).resolve_left hn
        have hv := protected_valid hp hc hr m
        have hd := improving_deficit hK hv.1 hv.2 hi
        omega
  have hd := step (deficit N K (h 0))
  have hv := protected_valid hp hc hr (deficit N K (h 0))
  exact (deficit_zero_iff hK hv.1 hv.2).mp (by omega)

end MindFormal.A595Trade
