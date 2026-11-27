import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Tools.A881CalibratedScan.SerialCalendar
set_option linter.style.header false
set_option linter.style.longLine false

/-! 11.9's one-pass calendar read off the native action record of any run.
On an outcome where the record's acts from index k₀ start at c and are Δ
apart, and the item shown since each act is the one the next act reads, the
j-th act falls at c + jΔ by summing the cycles (Sol's `calendarTime` and
`calendar_constant`); so an accept at the K-th act falls at c + KΔ, an end
after the n-th at c + nΔ, and over ranks 1,…,n the accept times average
c + (n+1)Δ/2 (Sol's `uniform_calendar_mean`). -/

namespace MindFormal.A926ScanCalendar
noncomputable section
open Set MindFormal.A881CalibratedScan

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- One pass on the record of G through its m-th act from k₀: the acts start at c and are Δ apart,
and the item shown since the (j-1)-th act is item j, read by the j-th act. -/
structure OnePass (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k₀ : ℕ) (c Δ : ℝ)
    (item : ℕ → Fin N → ℝ) (m : ℕ) : Prop where
  start : ∃ i, ((G.native H false).search k₀).event = some (c, i)
  step : ∀ j < m, ∀ t i, ((G.native H false).search (k₀ + j)).event = some (t, i) →
    ∃ i', ((G.native H false).search (k₀ + j + 1)).event = some (t + Δ, i')
  read : ∀ j, 1 ≤ j → j ≤ m → ∀ t t' i i',
    ((G.native H false).search (k₀ + j - 1)).event = some (t, i) →
    ((G.native H false).search (k₀ + j)).event = some (t', i') → ∀ s ∈ Ioc t t', G.input s = item j

/-- Accepting at the K-th: the acts 1,…,K-1 are the next act x and the K-th is the accept act a. -/
def AcceptsAt (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k₀ : ℕ) (a x : Fin N) (K : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ K → ∀ t i, ((G.native H false).search (k₀ + j)).event = some (t, i) →
    i = if j < K then x else a

/-- Ending after the L-th: the acts 1,…,L are the next act x. -/
def EndsAfter (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k₀ : ℕ) (x : Fin N) (L : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ L → ∀ t i, ((G.native H false).search (k₀ + j)).event = some (t, i) → i = x

variable {G : PhysicalGlobalData N n T Λ} {H : ℝ} {k₀ : ℕ} {c Δ : ℝ} {item : ℕ → Fin N → ℝ} {m : ℕ}

/-- Summing the cycles: the j-th act falls at calendarTime c Δ j. -/
theorem OnePass.times (P : OnePass G H k₀ c Δ item m) :
    ∀ j ≤ m, ∃ i, ((G.native H false).search (k₀ + j)).event =
      some (calendarTime c (fun _ ↦ Δ) j, i) := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨i, hi⟩ := P.start
    exact ⟨i, by simpa [calendarTime] using hi⟩
  | succ j ih =>
    intro hj
    obtain ⟨i, hi⟩ := ih (by omega)
    obtain ⟨i', hi'⟩ := P.step j (by omega) _ _ hi
    refine ⟨i', ?_⟩
    rw [show k₀ + (j + 1) = k₀ + j + 1 by ring, hi']
    congr 2
    simp only [calendarTime, Finset.sum_range_succ]
    ring

theorem calendar_at (c Δ : ℝ) (j : ℕ) : calendarTime c (fun _ ↦ Δ) j = c + j * Δ :=
  calendar_constant c Δ _ j (fun _ _ ↦ rfl)

/-- The j-th act falls at c + jΔ and reads item j, shown on (c+(j-1)Δ, c+jΔ]. -/
theorem OnePass.act (P : OnePass G H k₀ c Δ item m) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ m) :
    (∃ i, ((G.native H false).search (k₀ + j)).event = some (c + j * Δ, i)) ∧
      ∀ s ∈ Ioc (c + ((j : ℝ) - 1) * Δ) (c + j * Δ), G.input s = item j := by
  obtain ⟨i, hi⟩ := P.times (j - 1) (by omega)
  obtain ⟨i', hi'⟩ := P.times j hj
  rw [calendar_at] at hi hi'
  have e : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by push_cast [Nat.cast_sub h1]; ring
  rw [e] at hi
  exact ⟨⟨i', hi'⟩, P.read j h1 hj _ _ _ _ (by rwa [show k₀ + j - 1 = k₀ + (j - 1) by omega]) hi'⟩

/-- The present universal: on every outcome of every run whose record makes one pass through its
K-th act from c, Δ apart, and accepts at the K-th, the acts 1,…,K-1 are next acts at c + jΔ, the
accept falls at c + KΔ, and the item it accepts is item K, shown for the K-th cycle. -/
theorem accept_calendar {a x : Fin N} {K : ℕ} (P : OnePass G H k₀ c Δ item K) (hK : 1 ≤ K)
    (hl : AcceptsAt G H k₀ a x K) :
    (∀ j, 1 ≤ j → j < K → ((G.native H false).search (k₀ + j)).event = some (c + j * Δ, x)) ∧
      ((G.native H false).search (k₀ + K)).event = some (c + K * Δ, a) ∧
      ∀ s ∈ Ioc (c + ((K : ℝ) - 1) * Δ) (c + K * Δ), G.input s = item K := by
  refine ⟨fun j h1 hj ↦ ?_, ?_, (P.act hK le_rfl).2⟩
  · obtain ⟨i, hi⟩ := (P.act h1 hj.le).1
    rw [hi, hl j h1 hj.le _ _ hi, ite_eq_left hj]
  · obtain ⟨i, hi⟩ := (P.act hK le_rfl).1
    rw [hi, hl K hK le_rfl _ _ hi, ite_eq_right (lt_irrefl K)]

/-- The absent universal: on every outcome of every run whose record makes one pass through its
L-th act from c, Δ apart, with only next acts, every item 1,…,L is read once, the j-th at c + jΔ,
and the pass ends after the L-th act, at c + LΔ. -/
theorem end_calendar {x : Fin N} {L : ℕ} (P : OnePass G H k₀ c Δ item L) (hl : EndsAfter G H k₀ x L) :
    (∀ j, 1 ≤ j → j ≤ L → ((G.native H false).search (k₀ + j)).event = some (c + j * Δ, x) ∧
      ∀ s ∈ Ioc (c + ((j : ℝ) - 1) * Δ) (c + j * Δ), G.input s = item j) := by
  intro j h1 hj
  obtain ⟨⟨i, hi⟩, hw⟩ := P.act h1 hj
  exact ⟨by rw [hi, hl j h1 hj _ _ hi], hw⟩

/-- The rank average: for every list length L ≤ Lmax, runs at every rank K that make one pass and
accept at the K-th, and a run that makes one pass and ends after the L-th, all from c and Δ apart:
the accept times read from their records average c + (L+1)Δ/2, the end falls at c + LΔ, and one
added item raises the average by half the rise of the end. -/
theorem rank_mean {Gp : ℕ → ℕ → PhysicalGlobalData N n T Λ} {Ga : ℕ → PhysicalGlobalData N n T Λ}
    {a x : Fin N} {itemP : ℕ → ℕ → ℕ → Fin N → ℝ} {itemA : ℕ → ℕ → Fin N → ℝ} {Lmax : ℕ}
    (hp : ∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
      OnePass (Gp L K) H k₀ c Δ (itemP L K) K ∧ AcceptsAt (Gp L K) H k₀ a x K)
    (ha : ∀ L, 1 ≤ L → L ≤ Lmax → OnePass (Ga L) H k₀ c Δ (itemA L) L ∧ EndsAfter (Ga L) H k₀ x L) :
    ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
        (((Gp L K).native H false).search (k₀ + K)).event = some (Tp L K, a)) ∧
      (∀ L, 1 ≤ L → L ≤ Lmax → (((Ga L).native H false).search (k₀ + L)).event = some (A L, x)) ∧
      (∀ L, 1 ≤ L → L ≤ Lmax →
        (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = c + ((L : ℝ) + 1) * Δ / 2 ∧ A L = c + L * Δ) ∧
      (∀ L, 1 ≤ L → L + 1 ≤ Lmax →
        (∑ k ∈ Finset.range (L + 1), Tp (L + 1) (k + 1)) / ((L + 1 : ℕ) : ℝ) -
          (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = (A (L + 1) - A L) / 2) := by
  have hmean (L : ℕ) (hL : 1 ≤ L) := uniform_calendar_mean c Δ (fun _ ↦ Δ) L (by omega) (fun _ _ ↦ rfl)
  refine ⟨fun _ K ↦ calendarTime c (fun _ ↦ Δ) K, fun L ↦ calendarTime c (fun _ ↦ Δ) L,
    fun L K hK hKL hL ↦ ?_, fun L hL1 hL ↦ ?_, fun L hL1 _ ↦ hmean L hL1, fun L hL1 _ ↦ ?_⟩
  · obtain ⟨P, hl⟩ := hp L K hK hKL hL
    change _ = some (calendarTime c (fun _ ↦ Δ) K, a)
    rw [calendar_at]; exact (accept_calendar P hK hl).2.1
  · obtain ⟨P, hl⟩ := ha L hL1 hL
    change _ = some (calendarTime c (fun _ ↦ Δ) L, x)
    rw [calendar_at]; exact ((end_calendar P hl) L hL1 le_rfl).1
  · have h1 := hmean L hL1
    have h2 := hmean (L + 1) (by omega)
    rw [h1.1, h2.1]
    simp only [h1.2, h2.2]
    push_cast; ring

end
end MindFormal.A926ScanCalendar
