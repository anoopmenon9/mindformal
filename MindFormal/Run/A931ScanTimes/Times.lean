import MindFormal.Run.ActionHistory
import MindFormal.Tools.A881CalibratedScan.SerialCalendar
set_option linter.style.header false
set_option linter.style.longLine false

/-! 11.9's one-pass calendar on the item acts' times alone, over any record
(a sequence of timed action slots) and any input path. The j-th item act is
the record's slot k₀ + j; the first falls at c + Δ for a number c, successive
item acts are Δ apart, and item j is shown on a final part of cycle j (a
blank may precede it). Summing the cycles (Sol's `calendarTime`,
`calendar_constant`) puts the j-th item act at c + jΔ, so an accept at the
K-th falls at c + KΔ and an end after the n-th at c + nΔ, and over ranks
1,…,n the accept times average c + (n+1)Δ/2 (Sol's `uniform_calendar_mean`). -/

namespace MindFormal.A931ScanTimes
noncomputable section
open Set MindFormal.A881CalibratedScan

variable {C X : Type*}

/-- One pass through m items on the record rec with input path u: the j-th item act (slot k₀ + j)
is an act; the first falls at c + Δ, successive ones are Δ apart, and item j is shown on a final
part of cycle j, (t - Δ + ℓ, t] with 0 ≤ ℓ < Δ, t its act's time. -/
structure ItemPass (rec : ℕ → ActionSlot C) (u : ℝ → X) (k₀ : ℕ) (c Δ : ℝ) (item : ℕ → X)
    (m : ℕ) : Prop where
  first : ∃ i, rec (k₀ + 1) = (c + Δ, Sum.inl i)
  step : ∀ j, 1 ≤ j → j < m → ∀ t i, rec (k₀ + j) = (t, Sum.inl i) →
    ∃ i', rec (k₀ + j + 1) = (t + Δ, Sum.inl i')
  read : ∀ j, 1 ≤ j → j ≤ m → ∀ t i, rec (k₀ + j) = (t, Sum.inl i) →
    ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (t - Δ + ℓ) t, u s = item j

/-- Accepting at the K-th item: item acts 1,…,K-1 are the next act x and the K-th is the accept act a. -/
def AcceptsAt (rec : ℕ → ActionSlot C) (k₀ : ℕ) (a x : C) (K : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ K → ∀ t i, rec (k₀ + j) = (t, Sum.inl i) → i = if j < K then x else a

/-- Ending after the L-th item: item acts 1,…,L are the next act x. -/
def EndsAfter (rec : ℕ → ActionSlot C) (k₀ : ℕ) (x : C) (L : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ L → ∀ t i, rec (k₀ + j) = (t, Sum.inl i) → i = x

variable {rec : ℕ → ActionSlot C} {u : ℝ → X} {k₀ : ℕ} {c Δ : ℝ} {item : ℕ → X} {m : ℕ}

/-- Summing the cycles: the j-th item act falls at calendarTime c Δ j = c + jΔ. -/
theorem ItemPass.times (P : ItemPass rec u k₀ c Δ item m) :
    ∀ j, 1 ≤ j → j ≤ m → ∃ i, rec (k₀ + j) = (c + j * Δ, Sum.inl i) := by
  have h : ∀ j, 1 ≤ j → j ≤ m → ∃ i, rec (k₀ + j) = (calendarTime c (fun _ ↦ Δ) j, Sum.inl i) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨i, hi⟩ := P.first
      exact ⟨i, by rw [hi]; simp [calendarTime]⟩
    | succ j hj ih =>
      intro hjm
      obtain ⟨i, hi⟩ := ih (by omega)
      obtain ⟨i', hi'⟩ := P.step j hj (by omega) _ _ hi
      refine ⟨i', ?_⟩
      rw [show k₀ + (j + 1) = k₀ + j + 1 by ring, hi']
      congr 1
      simp only [calendarTime, Finset.sum_range_succ]
      ring
  intro j hj hjm
  obtain ⟨i, hi⟩ := h j hj hjm
  exact ⟨i, by rw [hi, calendar_constant c Δ _ j (fun _ _ ↦ rfl)]⟩

/-- The j-th item act falls at c + jΔ and item j is shown on a final part of its cycle. -/
theorem ItemPass.act (P : ItemPass rec u k₀ c Δ item m) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ m) :
    (∃ i, rec (k₀ + j) = (c + j * Δ, Sum.inl i)) ∧
      ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + j * Δ - Δ + ℓ) (c + j * Δ), u s = item j := by
  obtain ⟨i, hi⟩ := P.times j h1 hj
  exact ⟨⟨i, hi⟩, P.read j h1 hj _ _ hi⟩

/-- Present: a pass that accepts at the K-th item has its next acts at c + jΔ and its accept at
c + KΔ, and the accepted item is item K, shown on a final part of the K-th cycle. -/
theorem accept_times {a x : C} {K : ℕ} (P : ItemPass rec u k₀ c Δ item K) (hK : 1 ≤ K)
    (hl : AcceptsAt rec k₀ a x K) :
    (∀ j, 1 ≤ j → j < K → rec (k₀ + j) = (c + j * Δ, Sum.inl x)) ∧
      rec (k₀ + K) = (c + K * Δ, Sum.inl a) ∧
      ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + K * Δ - Δ + ℓ) (c + K * Δ), u s = item K := by
  refine ⟨fun j h1 hj ↦ ?_, ?_, (P.act hK le_rfl).2⟩
  · obtain ⟨i, hi⟩ := (P.act h1 hj.le).1
    rw [hi, hl j h1 hj.le _ _ hi, ite_eq_left hj]
  · obtain ⟨i, hi⟩ := (P.act hK le_rfl).1
    rw [hi, hl K hK le_rfl _ _ hi, ite_eq_right (lt_irrefl K)]

/-- Absent: a pass that ends after the L-th item reads every item once, the j-th act at c + jΔ
with item j on a final part of cycle j, and ends at c + LΔ. -/
theorem end_times {x : C} {L : ℕ} (P : ItemPass rec u k₀ c Δ item L) (hl : EndsAfter rec k₀ x L) :
    ∀ j, 1 ≤ j → j ≤ L → rec (k₀ + j) = (c + j * Δ, Sum.inl x) ∧
      ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + j * Δ - Δ + ℓ) (c + j * Δ), u s = item j := by
  intro j h1 hj
  obtain ⟨⟨i, hi⟩, hw⟩ := P.act h1 hj
  exact ⟨by rw [hi, hl j h1 hj _ _ hi], hw⟩

/-- The rank average: for list lengths L ≤ Lmax, passes at every rank K accepting at the K-th item
and passes ending after the L-th, all with the same c and Δ: the accept times read from the
records average c + (L+1)Δ/2, the end falls at c + LΔ, and one added item raises the average by
half the rise of the end. -/
theorem rank_mean {recP : ℕ → ℕ → ℕ → ActionSlot C} {uP : ℕ → ℕ → ℝ → X}
    {itemP : ℕ → ℕ → ℕ → X} {recA : ℕ → ℕ → ActionSlot C} {uA : ℕ → ℝ → X} {itemA : ℕ → ℕ → X}
    {a x : C} {Lmax : ℕ}
    (hp : ∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
      ItemPass (recP L K) (uP L K) k₀ c Δ (itemP L K) K ∧ AcceptsAt (recP L K) k₀ a x K)
    (ha : ∀ L, 1 ≤ L → L ≤ Lmax →
      ItemPass (recA L) (uA L) k₀ c Δ (itemA L) L ∧ EndsAfter (recA L) k₀ x L) :
    ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax → recP L K (k₀ + K) = (Tp L K, Sum.inl a)) ∧
      (∀ L, 1 ≤ L → L ≤ Lmax → recA L (k₀ + L) = (A L, Sum.inl x)) ∧
      (∀ L, 1 ≤ L → L ≤ Lmax →
        (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = c + ((L : ℝ) + 1) * Δ / 2 ∧ A L = c + L * Δ) ∧
      (∀ L, 1 ≤ L → L + 1 ≤ Lmax →
        (∑ k ∈ Finset.range (L + 1), Tp (L + 1) (k + 1)) / ((L + 1 : ℕ) : ℝ) -
          (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = (A (L + 1) - A L) / 2) := by
  have hmean (L : ℕ) (hL : 1 ≤ L) := uniform_calendar_mean c Δ (fun _ ↦ Δ) L (by omega) (fun _ _ ↦ rfl)
  have hc (K : ℕ) : calendarTime c (fun _ ↦ Δ) K = c + K * Δ := calendar_constant c Δ _ K (fun _ _ ↦ rfl)
  refine ⟨fun _ K ↦ calendarTime c (fun _ ↦ Δ) K, fun L ↦ calendarTime c (fun _ ↦ Δ) L,
    fun L K hK hKL hL ↦ ?_, fun L hL1 hL ↦ ?_, fun L hL1 _ ↦ hmean L hL1, fun L hL1 _ ↦ ?_⟩
  · obtain ⟨P, hl⟩ := hp L K hK hKL hL
    change _ = (calendarTime c (fun _ ↦ Δ) K, _)
    rw [hc]; exact (accept_times P hK hl).2.1
  · obtain ⟨P, hl⟩ := ha L hL1 hL
    change _ = (calendarTime c (fun _ ↦ Δ) L, _)
    rw [hc]; exact ((end_times P hl) L hL1 le_rfl).1
  · have h1 := hmean L hL1
    have h2 := hmean (L + 1) (by omega)
    rw [h1.1, h2.1]
    simp only [h1.2, h2.2]
    push_cast; ring

end
end MindFormal.A931ScanTimes
