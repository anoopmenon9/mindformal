import MindFormal.Tools.A595Trade.Routes
set_option linter.style.header false

/-! Blocks may contain any finite number of transfers. The proofs count
progress blocks separately from gross individual transfers. -/

namespace MindFormal.A595Trade
open Finset

def RankRoute (N K : ℕ) (h : ℕ → Finset ℕ) : Prop :=
  (∀ m, (h m).card = K ∧ h m ⊆ range N) ∧
    ∀ m, h (m+1) = h m ∨ deficit N K (h (m+1)) + 1 ≤ deficit N K (h m)

def RankPrefix (N K : ℕ) (h : ℕ → Finset ℕ) (T : ℕ) : Prop :=
  (∀ m ≤ T, (h m).card = K ∧ h m ⊆ range N) ∧
    ∀ m < T, h (m+1) = h m ∨ deficit N K (h (m+1)) + 1 ≤ deficit N K (h m)

def frozen (h : ℕ → Finset ℕ) (T m : ℕ) : Finset ℕ := h (min m T)

theorem rankPrefix_frozen {N K T : ℕ} {h : ℕ → Finset ℕ} (hr : RankPrefix N K h T) :
    RankRoute N K (frozen h T) := by
  refine ⟨fun m ↦ hr.1 _ (min_le_right _ _), ?_⟩
  intro m
  by_cases hm : m < T
  · simpa only [frozen, min_eq_left hm.le, min_eq_left (by omega : m+1 ≤ T)] using hr.2 m hm
  · left
    simp only [frozen, min_eq_right (by omega : T ≤ m+1), min_eq_right (by omega : T ≤ m)]

theorem progressCount_frozen (h : ℕ → Finset ℕ) (T : ℕ) :
    progressCount (frozen h T) T = progressCount h T := by
  classical
  apply Finset.sum_congr rfl
  intro j hj
  have hjT := mem_range.mp hj
  simp only [frozen, min_eq_left (by omega : j+1 ≤ T), min_eq_left hjT.le]

theorem rankRoute_accounting {N K : ℕ} {h : ℕ → Finset ℕ} (hr : RankRoute N K h)
    (m : ℕ) : progressCount h m + deficit N K (h m) ≤ deficit N K (h 0) := by
  classical
  induction m with
  | zero => simp [progressCount]
  | succ m ih =>
    rw [progressCount, sum_range_succ]
    change progressCount h m + (if h (m+1) = h m then 0 else 1) + _ ≤ _
    rcases hr.2 m with he | hd
    · simpa only [he, ite_true, add_zero] using ih
    · split_ifs <;> omega

theorem rankRoute_completion {N K : ℕ} {h : ℕ → Finset ℕ} (hK : K ≤ N)
    (hr : RankRoute N K h) (m : ℕ) (hm : deficit N K (h 0) ≤ progressCount h m) :
    h m = top N K := by
  have ha := rankRoute_accounting hr m
  exact (deficit_zero_iff hK (hr.1 m).1 (hr.1 m).2).mp (by omega)

theorem rankRoute_no_departure {N K : ℕ} {h : ℕ → Finset ℕ}
    (hr : RankRoute N K h) {m : ℕ} (hm : h m = top N K) :
    h (m+1) = top N K := by
  rcases hr.2 m with he | hd
  · exact he.trans hm
  · simp only [hm, deficit, Nat.sub_self] at hd
    omega

theorem rankRoute_sweeps {N K : ℕ} {h : ℕ → Finset ℕ} (hK : K ≤ N)
    (hr : RankRoute N K h)
    (coverage : ∀ m, h m ≠ top N K → h (m + 1) ≠ h m) :
    h (deficit N K (h 0)) = top N K ∧ deficit N K (h 0) ≤ K*(N-K) := by
  have step (m : ℕ) : deficit N K (h m) ≤ deficit N K (h 0) - m := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      by_cases ht : h m = top N K
      · rw [rankRoute_no_departure hr ht]
        simp [deficit]
      · have hd := (hr.2 m).resolve_left (coverage m ht)
        omega
  exact ⟨(deficit_zero_iff hK (hr.1 _).1 (hr.1 _).2).mp (by
    have := step (deficit N K (h 0)); omega), deficit_bound hK (hr.1 0).1⟩

theorem adjacent_missing_pair {N K : ℕ} {h : Finset ℕ} (hK : K ≤ N)
    (hc : h.card = K) (hr : h ⊆ range N) (hn : h ≠ top N K) :
    ∃ j, j+1 < N ∧ j ∈ h ∧ j+1 ∉ h := by
  classical
  obtain ⟨s, hs, b, hb, _, hbh, hsb⟩ := missing_pair hK hc hr hn
  have hbN := (mem_Ico.mp hb).2
  by_contra hnone
  have all (j : ℕ) (hj : s ≤ j) : j ≤ b → j ∈ h := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ ↦ hs
    | succ j hj ih =>
      intro hle
      have hjh := ih (by omega)
      by_contra hn'
      exact hnone ⟨j, by omega, hjh, hn'⟩
  exact hbh (all b hsb.le le_rfl)

theorem adjacent_deficit_exact {N K : ℕ} {h : Finset ℕ} {j : ℕ}
    (hK : K ≤ N) (hc : h.card = K) (hr : h ⊆ range N)
    (hj : j ∈ h) (hnext : j + 1 ∉ h) (hN : j + 1 < N) :
    deficit N K (transfer h j (j+1)) + 1 = deficit N K h := by
  simpa using improving_transfer_deficit hK hc hr hj hnext hN (by omega : j < j+1)

def connectedMeetings (i j : Fin 3) : Prop :=
  (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)

theorem connected_meetings : ∀ i j : Fin 3, ∃ k : Fin 3,
    (i = k ∨ connectedMeetings i k) ∧ (k = j ∨ connectedMeetings k j) := by
  intro i j
  refine ⟨0, ?_, ?_⟩
  · by_cases hi : i = 0
    · exact Or.inl hi
    · exact Or.inr (Or.inr ⟨rfl, hi⟩)
  · by_cases hj : j = 0
    · exact Or.inl hj.symm
    · exact Or.inr (Or.inl ⟨rfl, hj⟩)

theorem connected_nonterminal_sink : ({1} : Finset ℕ) ≠ top 3 1 ∧
    ¬ ∃ s b : Fin 3, s.val ∈ ({1} : Finset ℕ) ∧ b.val ∉ ({1} : Finset ℕ) ∧
      s < b ∧ connectedMeetings s b := by
  constructor
  · decide
  · rintro ⟨s, b, hs, _, hsb, hm⟩
    have hs1 : s.val = 1 := by simpa using hs
    rcases hm with ⟨hs0, _⟩ | ⟨hb0, _⟩
    · have : s.val = 0 := congrArg Fin.val hs0
      omega
    · have : b.val = 0 := congrArg Fin.val hb0
      have := Fin.lt_def.mp hsb
      omega

end MindFormal.A595Trade
