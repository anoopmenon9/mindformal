import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Equations.NativeRecursion
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set

/-- An initially qualifying singleton and strict post-release margins
determine the entire native clock. The event is proved from its search. -/
theorem one_native_clock {guard score : ℝ → Fin 1 → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (hH : 0 ≤ H)
    (h0 : 0 ≤ guard 0 0) (hquiet : ∀ t ∈ Icc pause H, guard t 0 < 0) :
    (S.search 0).event = some (0, 0) ∧
      (∀ k : ℕ, (S.search (k + 1)).event = none) := by
  have hfirst : (S.search 0).event = some (0, 0) := by
    obtain ⟨t, ht, he⟩ := native_first_certificate (S.search 0) 0
      (L := 0) (U := 0) (by rw [S.initial_release]) hH
      (fun t ht ht' _ ↦ by rw [S.initial_release] at ht; linarith) h0
      (fun _ _ j hj _ ↦ False.elim (hj (Subsingleton.elim _ _)))
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simpa only [ht0] using he
  refine ⟨hfirst, ?_⟩
  have hrelease : S.release 1 = pause := by simpa using S.next_release 0 0 0 hfirst
  intro k
  induction k with
  | zero =>
    apply native_deferral_certificate
    intro t ht i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact hquiet t (by simpa only [hrelease] using ht)
  | succ k ih => exact S.terminal (k + 1) ih

theorem empty_native_clock {guard score : ℝ → Fin 1 → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause)
    (hquiet : ∀ t ∈ Icc 0 H, guard t 0 < 0) :
    ∀ k : ℕ, (S.search k).event = none := by
  intro k
  induction k with
  | zero =>
    apply native_deferral_certificate
    intro t ht i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact hquiet t (by simpa only [S.initial_release] using ht)
  | succ k ih => exact S.terminal k ih

theorem one_native_pulse {guard score : ℝ → Fin 1 → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause)
    (hfirst : (S.search 0).event = some (0, 0))
    (hlater : ∀ k : ℕ, (S.search (k + 1)).event = none) (t : ℝ) :
    nativeFocusPulse S t 0 = if 0 ≤ t ∧ t < pause then 1 else 0 := by
  have he : (∃ n s, (S.search n).event = some (s, 0) ∧ s ≤ t ∧ t < s + pause) ↔
      0 ≤ t ∧ t < pause := by
    constructor
    · rintro ⟨n, s, hs, hst, hts⟩
      cases n with
      | zero =>
        rw [hfirst] at hs
        have hs0 : s = 0 := (Prod.mk.inj (Option.some.inj hs)).1.symm
        simpa only [hs0, zero_add] using And.intro hst hts
      | succ n => simp [hlater n] at hs
    · intro ht
      exact ⟨0, 0, hfirst, ht.1, by simpa using ht.2⟩
  simp only [nativeFocusPulse, he]

theorem empty_native_pulse {guard score : ℝ → Fin 1 → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause)
    (hempty : ∀ k : ℕ, (S.search k).event = none) (t : ℝ) :
    nativeFocusPulse S t 0 = 0 := by
  simp only [nativeFocusPulse, hempty, reduceCtorEq, false_and, exists_false, ite_false]

end
end MindFormal.CompanionNoisePilot
