import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Equations.NativeRecursion
import Mathlib.Algebra.Order.Floor.Ring
set_option linter.style.header false

/-! Native calendars from qualification and strict score dominance over
every qualified rival, on any native schedule: a dominant label is
selected at every release of the prefix, and its pulse is one there; an
actual event's own refractory window carries its label's pulse alone; and
the next release opens one pause later and selects a label that qualifies
and strictly out-scores every qualified rival at that instant. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set

variable {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}

/-- A label qualified and strictly dominant on [0,T] wins every release kρ ≤ T. -/
theorem dominant_calendar_prefix (S : NativeSchedule guard score H pause) {T : ℝ} (hT : T ≤ H)
    (w : Fin N) (hq : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ guard t w)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, j ≠ w → 0 ≤ guard t j → score t j < score t w) :
    ∀ k : ℕ, (k : ℝ) * pause ≤ T → (S.search k).event = some ((k : ℝ) * pause, w) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (0 : ℝ) ≤ T := by simpa using hk
    have he := native_first_certificate (S.search 0) w
      (L := 0) (U := 0) (by rw [S.initial_release]) (h0.trans hT)
      (fun t ht ht' _ ↦ by rw [S.initial_release] at ht; linarith)
      (hq 0 ⟨le_rfl, h0⟩)
      (fun t ht j hj hjq ↦ by
        have := le_antisymm ht.2 ht.1; subst this
        exact ⟨hq 0 ⟨le_rfl, h0⟩, hd 0 ⟨le_rfl, h0⟩ j hj hjq⟩)
    obtain ⟨t, ht, he⟩ := he
    simpa only [le_antisymm ht.2 ht.1, Nat.cast_zero, zero_mul] using he
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) * pause ≤ T := by
      have := S.positive_pause
      push_cast at hk
      nlinarith
    have hrel := S.next_release k _ w (ih hk')
    have hrel' : S.release (k + 1) = ((k + 1 : ℕ) : ℝ) * pause := by
      rw [hrel]; push_cast; ring
    have hU : 0 ≤ ((k + 1 : ℕ) : ℝ) * pause := mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le
    obtain ⟨t, ht, he⟩ := native_first_certificate (S.search (k + 1)) w
      (L := ((k + 1 : ℕ) : ℝ) * pause) (U := ((k + 1 : ℕ) : ℝ) * pause)
      (by rw [hrel']) (hk.trans hT)
      (fun t ht ht' _ ↦ by rw [hrel'] at ht; linarith)
      (hq _ ⟨hU, hk⟩)
      (fun t ht j hj hjq ↦ by
        have := le_antisymm ht.2 ht.1; subst this
        exact ⟨hq _ ⟨hU, hk⟩, hd _ ⟨hU, hk⟩ j hj hjq⟩)
    simpa only [le_antisymm ht.2 ht.1] using he

/-- The same dominance determines the actual half-open pulse on [0,T]. -/
theorem dominant_calendar_pulse (S : NativeSchedule guard score H pause) {T : ℝ} (hT : T ≤ H)
    (w : Fin N) (hq : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ guard t w)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, j ≠ w → 0 ≤ guard t j → score t j < score t w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    nativeFocusPulse S t w = 1 ∧ ∀ j, j ≠ w → nativeFocusPulse S t j = 0 := by
  classical
  have hp := S.positive_pause
  have hcal := dominant_calendar_prefix S hT w hq hd
  let k := ⌊t / pause⌋₊
  have hk : (k : ℝ) * pause ≤ t :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht.1 hp.le))
  have hkt : t < (k : ℝ) * pause + pause := by
    have := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t / pause))
    nlinarith
  have he := hcal k (hk.trans ht.2)
  constructor
  · unfold nativeFocusPulse
    exact ite_eq_left ⟨k, (k : ℝ) * pause, he, hk, hkt⟩
  · intro j hj
    unfold nativeFocusPulse
    apply ite_eq_right
    rintro ⟨n, s, hn, hst, _⟩
    have hns : (n : ℝ) * pause ≤ s := native_event_time_lower S n s j hn
    have hnT : (n : ℝ) * pause ≤ T := hns.trans (hst.trans ht.2)
    rw [hcal n hnT] at hn
    exact hj (Prod.mk.inj (Option.some.inj hn)).2.symm

/-- An actual event's own refractory window carries its label's pulse alone. -/
theorem event_window_pulse (S : NativeSchedule guard score H pause) {k : ℕ} {s : ℝ} {w : Fin N}
    (he : (S.search k).event = some (s, w)) {t : ℝ} (hst : s ≤ t) (hts : t < s + pause) :
    nativeFocusPulse S t w = 1 ∧ ∀ j, j ≠ w → nativeFocusPulse S t j = 0 := by
  classical
  constructor
  · unfold nativeFocusPulse
    exact ite_eq_left ⟨k, s, he, hst, hts⟩
  · intro j hj
    unfold nativeFocusPulse
    apply ite_eq_right
    rintro ⟨n, s', hn, hst', hts'⟩
    rcases lt_trichotomy n k with hlt | heq | hgt
    · have := native_event_separated S hlt hn he; linarith
    · subst heq
      rw [he] at hn
      exact hj (Prod.mk.inj (Option.some.inj hn)).2.symm
    · have := native_event_separated S hgt he hn; linarith

/-- The next release opens one pause after an actual event and, if a label
qualifies and strictly out-scores every qualified rival at that instant
(within H), selects it there. -/
theorem next_event_dominant (S : NativeSchedule guard score H pause) {k : ℕ} {s : ℝ} {w w' : Fin N}
    (he : (S.search k).event = some (s, w)) (hH : s + pause ≤ H)
    (hq : 0 ≤ guard (s + pause) w')
    (hd : ∀ j, j ≠ w' → 0 ≤ guard (s + pause) j → score (s + pause) j < score (s + pause) w') :
    (S.search (k + 1)).event = some (s + pause, w') := by
  have hrel := S.next_release k s w he
  obtain ⟨t, ht, he'⟩ := native_first_certificate (S.search (k + 1)) w'
    (L := s + pause) (U := s + pause) (by rw [hrel]) hH
    (fun t ht ht' _ ↦ by rw [hrel] at ht; linarith) hq
    (fun t ht j hj hjq ↦ by
      have := le_antisymm ht.2 ht.1; subst this
      exact ⟨hq, hd j hj hjq⟩)
  rwa [le_antisymm ht.2 ht.1] at he'

end
end MindFormal.A908NativePairs
