import MindFormal.Run.A939ScanIndex.Times
set_option linter.style.header false
set_option linter.style.longLine false

/-! 11.9.2's rank average with each run's pass at its own record slot and its
own start: the present run at rank K of an L-item list passes from slot
kP L K with its j-th item act at τP L K + c + jΔ, the absent run from slot
kA L with its j-th at τA L + c + jΔ. Each search time is read from its own
start, T - τ, and over ranks 1,…,L these average c + (L+1)Δ/2 against the
absent c + LΔ (Sol's `calendar_constant` and `uniform_calendar_mean`). -/

namespace MindFormal.A942ScanStart
noncomputable section
open MindFormal.A881CalibratedScan MindFormal.A939ScanIndex

variable {C : Type*}

/-- The rank average with each run's own pass slot and start: the accept and end times read from
the records, less each run's start, average c + (L+1)Δ/2 and equal c + LΔ, and one added item
raises the average by half the rise of the end. -/
theorem own_start_mean {recP : ℕ → ℕ → ℕ → ActionSlot C} {recA : ℕ → ℕ → ActionSlot C}
    {kP : ℕ → ℕ → ℕ} {kA : ℕ → ℕ} {τP : ℕ → ℕ → ℝ} {τA : ℕ → ℝ} {c Δ : ℝ} {a x : C} {Lmax : ℕ}
    (hp : ∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
      ItemPass (recP L K) (kP L K) (τP L K + c) Δ K ∧ AcceptsAt (recP L K) (kP L K) a x K)
    (ha : ∀ L, 1 ≤ L → L ≤ Lmax →
      ItemPass (recA L) (kA L) (τA L + c) Δ L ∧ EndsAfter (recA L) (kA L) x L) :
    ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax → recP L K (kP L K + K - 1) = (Tp L K, Sum.inl a)) ∧
      (∀ L, 1 ≤ L → L ≤ Lmax → recA L (kA L + L - 1) = (A L, Sum.inl x)) ∧
      (∀ L, 1 ≤ L → L ≤ Lmax →
        (∑ k ∈ Finset.range L, (Tp L (k + 1) - τP L (k + 1))) / L = c + ((L : ℝ) + 1) * Δ / 2 ∧
        A L - τA L = c + L * Δ) ∧
      (∀ L, 1 ≤ L → L + 1 ≤ Lmax →
        (∑ k ∈ Finset.range (L + 1), (Tp (L + 1) (k + 1) - τP (L + 1) (k + 1))) / ((L + 1 : ℕ) : ℝ) -
          (∑ k ∈ Finset.range L, (Tp L (k + 1) - τP L (k + 1))) / L =
            ((A (L + 1) - τA (L + 1)) - (A L - τA L)) / 2) := by
  have hmean (L : ℕ) (hL : 1 ≤ L) := uniform_calendar_mean c Δ (fun _ ↦ Δ) L (by omega) (fun _ _ ↦ rfl)
  have hc (K : ℕ) : calendarTime c (fun _ ↦ Δ) K = c + K * Δ := calendar_constant c Δ _ K (fun _ _ ↦ rfl)
  refine ⟨fun L K ↦ τP L K + calendarTime c (fun _ ↦ Δ) K,
    fun L ↦ τA L + calendarTime c (fun _ ↦ Δ) L, fun L K hK hKL hL ↦ ?_, fun L hL1 hL ↦ ?_,
    fun L hL1 _ ↦ ?_, fun L hL1 _ ↦ ?_⟩
  · obtain ⟨P, hl⟩ := hp L K hK hKL hL
    change _ = (τP L K + calendarTime c (fun _ ↦ Δ) K, _)
    rw [(accept_times (u := fun _ ↦ ()) (item := fun _ ↦ ()) P hK hl).2.1, hc]
    congr 1; ring
  · obtain ⟨P, hl⟩ := ha L hL1 hL
    change _ = (τA L + calendarTime c (fun _ ↦ Δ) L, _)
    rw [(end_times (u := fun _ ↦ ()) (item := fun _ ↦ ()) P hl).1 L hL1 le_rfl, hc]
    congr 1; ring
  · simp only [add_sub_cancel_left]
    exact hmean L hL1
  · simp only [add_sub_cancel_left]
    have h1 := hmean L hL1
    have h2 := hmean (L + 1) (by omega)
    rw [h1.1, h2.1, h1.2, h2.2]
    push_cast; ring

end
end MindFormal.A942ScanStart
