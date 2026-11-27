import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Run.GroupsWorld.CompleteSignals
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Native records of any given continuation, read from its own path. The first slot is
searched from the entering release; at that release the eligible content of largest score
wins, ties going to the earlier content in the instance's order; a slot whose next release
finds every guard negative through the horizon is empty, and so is every later slot. With a
single recorded focus event the mode read by the run is the entering pulse together with that
event's pulse. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)
  {H : ℝ≥0} {ω : Ω} {a : A} {c : Bool}

theorem nativeRelease_zero : r.nativeRelease H ω a c 0 = r.release a ω c := by
  unfold ObservedContinuation.nativeRelease
  rw [(r.nativeSchedule H ω a c).initial_release]
  exact max_eq_right (r.release a ω c).coe_nonneg

theorem nativeRelease_next {k : ℕ} {t : ℝ} {i : Fin (N a)}
    (he : (r.nativeSearch H ω a c k).event = some (t, i)) :
    r.nativeRelease H ω a c (k + 1) = t + (r.member a).pause c := by
  have ht := (r.nativeSearch H ω a c k).attained t i he
  have he' : ((r.nativeSchedule H ω a c).search k).event = some (t, i) := he
  unfold ObservedContinuation.nativeRelease
  rw [(r.nativeSchedule H ω a c).next_release k t i he']
  have hd : (r.release a ω c : ℝ) ≤ t := (le_max_right _ _).trans ht.1
  have hp := r.pause_positive a c
  exact max_eq_left (by linarith)

theorem slot_of_none {k : ℕ} (he : (r.nativeSearch H ω a c k).event = none) :
    (r.records H ω a c).val.val k = emptyActionSlot (Fin (N a)) := by
  rw [r.native_record_slot, he]

theorem none_of_slot {k : ℕ}
    (hk : (r.records H ω a c).val.val k = emptyActionSlot (Fin (N a))) :
    (r.nativeSearch H ω a c k).event = none := by
  rw [r.native_record_slot] at hk
  cases he : (r.nativeSearch H ω a c k).event with
  | none => rfl
  | some p =>
    rw [he] at hk
    simp [emptyActionSlot] at hk

theorem some_of_slot {k : ℕ} {t : ℝ} {w : Fin (N a)}
    (hk : (r.records H ω a c).val.val k = (t, Sum.inl w)) :
    (r.nativeSearch H ω a c k).event = some (t, w) := by
  rw [r.native_record_slot] at hk
  cases he : (r.nativeSearch H ω a c k).event with
  | none =>
    rw [he] at hk
    simp [emptyActionSlot] at hk
  | some p =>
    rw [he] at hk
    simp only [Prod.mk.injEq, Sum.inl.injEq] at hk
    rw [← hk.1, ← hk.2]

/-- Deferral through the horizon is permanent. -/
theorem slot_empty_succ {k : ℕ}
    (hk : (r.records H ω a c).val.val k = emptyActionSlot (Fin (N a))) :
    (r.records H ω a c).val.val (k + 1) = emptyActionSlot (Fin (N a)) := by
  apply slot_of_none
  exact (r.nativeSchedule H ω a c).terminal k (none_of_slot r hk)

theorem slot_empty_from {k : ℕ}
    (hk : (r.records H ω a c).val.val k = emptyActionSlot (Fin (N a))) :
    ∀ j, k ≤ j → (r.records H ω a c).val.val j = emptyActionSlot (Fin (N a)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hk
  | succ j _ ih => exact slot_empty_succ r ih

/-- At the entering release, the eligible content of largest score wins the first slot, a
tie going to the content earlier in the instance's order. -/
theorem slot_winner (w : Fin (N a)) (hrel : (r.release a ω c : ℝ) ≤ H)
    (hq : 0 ≤ r.nativeGuard H ω a c (r.release a ω c) w)
    (hdom : ∀ j, 0 ≤ r.nativeGuard H ω a c (r.release a ω c) j →
      r.nativeScore H ω a c (r.release a ω c) j ≤ r.nativeScore H ω a c (r.release a ω c) w ∧
      (r.nativeScore H ω a c (r.release a ω c) j =
        r.nativeScore H ω a c (r.release a ω c) w → w ≤ j)) :
    (r.records H ω a c).val.val 0 = ((r.release a ω c : ℝ), Sum.inl w) := by
  have h0 := nativeRelease_zero r (H := H) (ω := ω) (a := a) (c := c)
  rw [r.native_record_slot]
  cases he : (r.nativeSearch H ω a c 0).event with
  | none =>
    have hn := (r.nativeSearch H ω a c 0).deferred he (r.release a ω c)
      ⟨h0.le, hrel⟩ w
    exact absurd hq (not_le.mpr hn)
  | some p =>
    obtain ⟨t, i⟩ := p
    have ha := (r.nativeSearch H ω a c 0).attained t i he
    have hrt : (r.release a ω c : ℝ) ≤ t := h0.symm.le.trans ha.1
    have htr : t = r.release a ω c := by
      by_contra hne
      have hlt : (r.release a ω c : ℝ) < t := lt_of_le_of_ne hrt (Ne.symm hne)
      have := (r.nativeSearch H ω a c 0).earliest t i he (r.release a ω c) h0.le hlt w
      exact absurd hq (not_le.mpr this)
    subst htr
    have hmax := (r.nativeSearch H ω a c 0).maximal _ i he w hq
    obtain ⟨hle, hpr⟩ := hdom i ha.2.2
    have heq : r.nativeScore H ω a c (r.release a ω c) i =
        r.nativeScore H ω a c (r.release a ω c) w := le_antisymm hle hmax
    have h1 := (r.nativeSearch H ω a c 0).priority _ i he w hq heq.symm
    have h2 := hpr heq
    have hiw : i = w := le_antisymm h1 h2
    subst hiw
    rfl

/-- After a recorded event, the next slot is empty when every guard is negative from that
event's release through the horizon (in particular when that release is after the horizon). -/
theorem slot_next_empty {k : ℕ} {t₀ : ℝ} {w : Fin (N a)}
    (hk : (r.records H ω a c).val.val k = (t₀, Sum.inl w))
    (hquiet : ∀ t ∈ Icc (t₀ + (r.member a).pause c) (H : ℝ), ∀ j,
      r.nativeGuard H ω a c t j < 0) :
    (r.records H ω a c).val.val (k + 1) = emptyActionSlot (Fin (N a)) := by
  apply r.native_defers
  rw [nativeRelease_next r (some_of_slot r hk)]
  exact hquiet

/-- A history with one event, at `t₀` on `w`, gives `w`'s pulse on `[t₀, t₀ + pause)`. -/
theorem historyPulse_single {C : Type*} [DecidableEq C] (pause : ℝ) (h : FiniteActionHistory C)
    {t₀ : ℝ} {w : C} (h0 : h.val 0 = (t₀, Sum.inl w))
    (hrest : ∀ k, 1 ≤ k → h.val k = emptyActionSlot C) (t : ℝ) (i : C) :
    historyPulse pause h t i = if i = w ∧ t₀ ≤ t ∧ t < t₀ + pause then 1 else 0 := by
  unfold historyPulse
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hl, h1, h2⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [h0] at hl h1 h2
      simp only [Sum.inl.injEq] at hl
      exact ⟨hl.symm, h1, h2⟩
    · rw [hrest k hk] at hl
      simp [emptyActionSlot] at hl
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨0, by rw [h0], by rw [h0]; exact h1, by rw [h0]; exact h2⟩

/-- An empty history gives no pulse. -/
theorem historyPulse_empty {C : Type*} (pause : ℝ) (h : FiniteActionHistory C)
    (hrest : ∀ k, h.val k = emptyActionSlot C) (t : ℝ) (i : C) :
    historyPulse pause h t i = 0 := by
  unfold historyPulse
  split_ifs with hk
  · obtain ⟨k, hl, -⟩ := hk
    rw [hrest k] at hl
    simp [emptyActionSlot] at hl
  · rfl

/-- With one recorded focus event through the horizon, the mode read by the run is the
entering pulse together with that event's pulse. -/
theorem rawMode_single {t₀ : ℝ} {w : Fin (N a)}
    (h0 : (r.records H ω a true).val.val 0 = (t₀, Sum.inl w))
    (h1 : (r.records H ω a true).val.val 1 = emptyActionSlot (Fin (N a)))
    {t : ℝ≥0} (ht : t ≤ H) (i : Fin (N a)) :
    r.rawMode t ω a i = max (if (t : ℝ) < r.pulseRemaining a ω i then 1 else 0)
      (if i = w ∧ t₀ ≤ t ∧ (t : ℝ) < t₀ + (r.member a).pause true then 1 else 0) := by
  classical
  rw [r.rawMode_horizon ht ω]
  change max _ (historyPulse _ _ _ _) = _
  rw [historyPulse_single _ _ h0 (fun k hk ↦ slot_empty_from r h1 k hk)]

/-- With no recorded focus event through the horizon, the mode is the entering pulse. -/
theorem rawMode_none
    (h0 : (r.records H ω a true).val.val 0 = emptyActionSlot (Fin (N a)))
    {t : ℝ≥0} (ht : t ≤ H) (i : Fin (N a)) :
    r.rawMode t ω a i = if (t : ℝ) < r.pulseRemaining a ω i then 1 else 0 := by
  rw [r.rawMode_horizon ht ω]
  change max _ (historyPulse _ _ _ _) = _
  rw [historyPulse_empty _ _ (fun k ↦ slot_empty_from r h0 k (Nat.zero_le k))]
  split_ifs <;> norm_num

/-- On a horizon shorter than the pause, a first event is never followed by another. -/
theorem slot_one_empty_short {t₀ : ℝ} {w : Fin (N a)}
    (h0 : (r.records H ω a c).val.val 0 = (t₀, Sum.inl w))
    (hshort : (H : ℝ) < t₀ + (r.member a).pause c) :
    (r.records H ω a c).val.val 1 = emptyActionSlot (Fin (N a)) :=
  slot_next_empty r h0 fun _ ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hshort)

end
end MindFormal.A761WidthSharpness
