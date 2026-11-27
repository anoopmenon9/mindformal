import MindFormal.Run.ActionHistory
import MindFormal.Tools.A881CalibratedScan.SerialCalendar
set_option linter.style.header false
set_option linter.style.longLine false

/-! 11.9's one-pass calendar on the item acts' times alone, over any record
(a sequence of timed action slots). The j-th item act (j ≥ 1) is the record's
slot k₀ + j - 1, so k₀ = 0 admits a record that opens with the pass; the first
falls at c + Δ for a number c and successive item acts are Δ apart. Summing
the cycles (Sol's `calendarTime`, `calendar_constant`) puts the j-th item act
at c + jΔ, so an accept at the K-th falls at c + KΔ and an end after the n-th
at c + nΔ, and over ranks 1,…,n the accept times average c + (n+1)Δ/2 (Sol's
`uniform_calendar_mean`). Which item each act reads (item j shown on a final
part of cycle j, a blank allowed before it) is a separate premise, used only
to name the accepted item. -/

namespace MindFormal.A939ScanIndex
noncomputable section
open Set MindFormal.A881CalibratedScan

variable {C X : Type*}

/-- One pass through m items on the record rec: the j-th item act (slot k₀ + j - 1, 1 ≤ j ≤ m) is
an act; the first falls at c + Δ and successive ones are Δ apart. -/
structure ItemPass (rec : ℕ → ActionSlot C) (k₀ : ℕ) (c Δ : ℝ) (m : ℕ) : Prop where
  first : ∃ i, rec k₀ = (c + Δ, Sum.inl i)
  step : ∀ j, 1 ≤ j → j < m → ∀ t i, rec (k₀ + j - 1) = (t, Sum.inl i) →
    ∃ i', rec (k₀ + j) = (t + Δ, Sum.inl i')

/-- Item j is shown on a final part (t - Δ + ℓ, t] of cycle j, 0 ≤ ℓ < Δ, t the j-th item act's time. -/
def ItemsShown (rec : ℕ → ActionSlot C) (u : ℝ → X) (k₀ : ℕ) (Δ : ℝ) (item : ℕ → X) (m : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ m → ∀ t i, rec (k₀ + j - 1) = (t, Sum.inl i) →
    ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (t - Δ + ℓ) t, u s = item j

/-- Accepting at the K-th item: item acts 1,…,K-1 are the next act x and the K-th is the accept act a. -/
def AcceptsAt (rec : ℕ → ActionSlot C) (k₀ : ℕ) (a x : C) (K : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ K → ∀ t i, rec (k₀ + j - 1) = (t, Sum.inl i) → i = if j < K then x else a

/-- Ending after the L-th item: item acts 1,…,L are the next act x. -/
def EndsAfter (rec : ℕ → ActionSlot C) (k₀ : ℕ) (x : C) (L : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ L → ∀ t i, rec (k₀ + j - 1) = (t, Sum.inl i) → i = x

variable {rec : ℕ → ActionSlot C} {u : ℝ → X} {k₀ : ℕ} {c Δ : ℝ} {item : ℕ → X} {m : ℕ}

/-- Summing the cycles: the j-th item act falls at calendarTime c Δ j = c + jΔ. -/
theorem ItemPass.times (P : ItemPass rec k₀ c Δ m) :
    ∀ j, 1 ≤ j → j ≤ m → ∃ i, rec (k₀ + j - 1) = (c + j * Δ, Sum.inl i) := by
  have h : ∀ j, 1 ≤ j → j ≤ m →
      ∃ i, rec (k₀ + j - 1) = (calendarTime c (fun _ ↦ Δ) j, Sum.inl i) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨i, hi⟩ := P.first
      exact ⟨i, by rw [show k₀ + 1 - 1 = k₀ by omega, hi]; simp [calendarTime]⟩
    | succ j hj ih =>
      intro hjm
      obtain ⟨i, hi⟩ := ih (by omega)
      obtain ⟨i', hi'⟩ := P.step j hj (by omega) _ _ hi
      refine ⟨i', ?_⟩
      rw [show k₀ + (j + 1) - 1 = k₀ + j by omega, hi']
      congr 1
      simp only [calendarTime, Finset.sum_range_succ]
      ring
  intro j hj hjm
  obtain ⟨i, hi⟩ := h j hj hjm
  exact ⟨i, by rw [hi, calendar_constant c Δ _ j (fun _ _ ↦ rfl)]⟩

/-- Present: a pass that accepts at the K-th item has its next acts at c + jΔ and its accept at
c + KΔ; if item j is shown on a final part of cycle j, the accepted item is item K. -/
theorem accept_times {a x : C} {K : ℕ} (P : ItemPass rec k₀ c Δ K) (hK : 1 ≤ K)
    (hl : AcceptsAt rec k₀ a x K) :
    (∀ j, 1 ≤ j → j < K → rec (k₀ + j - 1) = (c + j * Δ, Sum.inl x)) ∧
      rec (k₀ + K - 1) = (c + K * Δ, Sum.inl a) ∧
      (ItemsShown rec u k₀ Δ item K →
        ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + K * Δ - Δ + ℓ) (c + K * Δ), u s = item K) := by
  obtain ⟨iK, hiK⟩ := P.times K hK le_rfl
  refine ⟨fun j h1 hj ↦ ?_, ?_, fun hs ↦ hs K hK le_rfl _ _ hiK⟩
  · obtain ⟨i, hi⟩ := P.times j h1 hj.le
    rw [hi, hl j h1 hj.le _ _ hi, ite_eq_left hj]
  · rw [hiK, hl K hK le_rfl _ _ hiK, ite_eq_right (lt_irrefl K)]

/-- Absent: a pass that ends after the L-th item has every item act a next act, the j-th at c + jΔ,
and ends at c + LΔ; if item j is shown on a final part of cycle j, every item is read once. -/
theorem end_times {x : C} {L : ℕ} (P : ItemPass rec k₀ c Δ L) (hl : EndsAfter rec k₀ x L) :
    (∀ j, 1 ≤ j → j ≤ L → rec (k₀ + j - 1) = (c + j * Δ, Sum.inl x)) ∧
      (ItemsShown rec u k₀ Δ item L → ∀ j, 1 ≤ j → j ≤ L →
        ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + j * Δ - Δ + ℓ) (c + j * Δ), u s = item j) := by
  refine ⟨fun j h1 hj ↦ ?_, fun hs j h1 hj ↦ ?_⟩
  · obtain ⟨i, hi⟩ := P.times j h1 hj
    rw [hi, hl j h1 hj _ _ hi]
  · obtain ⟨i, hi⟩ := P.times j h1 hj
    exact hs j h1 hj _ _ hi

/-- The rank average: for list lengths L ≤ Lmax, passes at every rank K accepting at the K-th item
and passes ending after the L-th, all with the same c and Δ: the accept times read from the
records average c + (L+1)Δ/2, the end falls at c + LΔ, and one added item raises the average by
half the rise of the end. -/
theorem rank_mean {recP : ℕ → ℕ → ℕ → ActionSlot C} {recA : ℕ → ℕ → ActionSlot C}
    {a x : C} {Lmax : ℕ}
    (hp : ∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax → ItemPass (recP L K) k₀ c Δ K ∧ AcceptsAt (recP L K) k₀ a x K)
    (ha : ∀ L, 1 ≤ L → L ≤ Lmax → ItemPass (recA L) k₀ c Δ L ∧ EndsAfter (recA L) k₀ x L) :
    ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax → recP L K (k₀ + K - 1) = (Tp L K, Sum.inl a)) ∧
      (∀ L, 1 ≤ L → L ≤ Lmax → recA L (k₀ + L - 1) = (A L, Sum.inl x)) ∧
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
    rw [hc]; exact (accept_times (u := fun _ ↦ ()) (item := fun _ ↦ ()) P hK hl).2.1
  · obtain ⟨P, hl⟩ := ha L hL1 hL
    change _ = (calendarTime c (fun _ ↦ Δ) L, _)
    rw [hc]; exact (end_times (u := fun _ ↦ ()) (item := fun _ ↦ ()) P hl).1 L hL1 le_rfl
  · have h1 := hmean L hL1
    have h2 := hmean (L + 1) (by omega)
    rw [h1.1, h2.1]
    simp only [h1.2, h2.2]
    push_cast; ring

end
end MindFormal.A939ScanIndex
