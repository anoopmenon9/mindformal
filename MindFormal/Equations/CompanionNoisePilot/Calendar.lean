import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Equations.NativeRecursion
import Mathlib.Algebra.Order.Floor.Ring
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set

/-- Qualification of one label and strict exclusion of its rivals on a
prefix force each actual native release on that prefix to be immediate. -/
theorem native_calendar_prefix {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause T : ℝ} (S : NativeSchedule guard score H pause) (hT : T ≤ H)
    (w : Fin N) (hq : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ guard t w)
    (hr : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, j ≠ w → guard t j < 0) :
    ∀ k : ℕ, (k : ℝ) * pause ≤ T →
      (S.search k).event = some ((k : ℝ) * pause, w) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have he := native_first_certificate (S.search 0) w
      (L := 0) (U := 0) (by rw [S.initial_release]) (by simpa using hk.trans hT)
      (fun t ht ht' _ ↦ by rw [S.initial_release] at ht; linarith)
      (hq 0 ⟨le_rfl, by simpa using hk⟩)
      (fun t ht j hj hjq ↦ False.elim ((not_lt_of_ge hjq)
        (hr t ⟨ht.1, ht.2.trans (by simpa using hk)⟩ j hj)))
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
    obtain ⟨t, ht, he⟩ := native_first_certificate (S.search (k + 1)) w
      (L := ((k + 1 : ℕ) : ℝ) * pause) (U := ((k + 1 : ℕ) : ℝ) * pause)
      (by rw [hrel']) (hk.trans hT)
      (fun t ht ht' _ ↦ by rw [hrel'] at ht; linarith)
      (hq _ ⟨mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le, hk⟩)
      (fun t ht j hj hjq ↦ False.elim ((not_lt_of_ge hjq)
        (hr t ⟨(mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le).trans ht.1,
          ht.2.trans hk⟩ j hj)))
    simpa only [le_antisymm ht.2 ht.1] using he

/-- The same prefix margins determine the actual half-open pulse,
including each release instant and the terminal horizon. -/
theorem native_calendar_pulse {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause T : ℝ} (S : NativeSchedule guard score H pause) (hT : T ≤ H)
    (w : Fin N) (hq : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ guard t w)
    (hr : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, j ≠ w → guard t j < 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    nativeFocusPulse S t w = 1 ∧ ∀ j, j ≠ w → nativeFocusPulse S t j = 0 := by
  classical
  have hp := S.positive_pause
  let k := ⌊t / pause⌋₊
  have hk : (k : ℝ) * pause ≤ t :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht.1 hp.le))
  have hkt : t < (k : ℝ) * pause + pause := by
    have := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t / pause))
    nlinarith
  have he := native_calendar_prefix S hT w hq hr k (hk.trans ht.2)
  constructor
  · unfold nativeFocusPulse
    exact ite_eq_left ⟨k, (k : ℝ) * pause, he, hk, hkt⟩
  · intro j hj
    unfold nativeFocusPulse
    apply ite_eq_right
    rintro ⟨n, s, he, hst, _⟩
    have hn : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg n) hp.le).trans
      (native_event_time_lower S n s j he)
    exact (not_lt_of_ge ((S.search n).attained s j he).2.2)
      (hr s ⟨hn, hst.trans ht.2⟩ j hj)

end
end MindFormal.CompanionNoisePilot
