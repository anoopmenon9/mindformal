/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.DwellLaw
set_option linter.style.header false

/-! Paper 2, long-run attention, (8)'s second half: a content that is IV's qualifying winner
throughout a window of the pause's length is natively selected in that window, whatever the
phase of the refractory clock; and every native selection in a window where it is the winner
selects it. When every content always qualifies, IV selects at exactly `0, ρ, 2ρ, …`. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set A1029AttentionTiming
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Every native selection inside a window where `j` is the winner selects `j`. -/
theorem events_select (G : PhysicalGlobalData N n T Λ) {I : Set ℝ} {j : Fin N}
    (hw : ∀ t ∈ I, NativeWinner (focusGuard G t) (focusScore G t) j) {k : ℕ} {t : ℝ} {l : Fin N}
    (he : G.event true k = some (t, l)) (ht : t ∈ I) : l = j :=
  nativeWinner_unique (run_wins_of_event G he) (hw t ht)

/-- **The plateau selects.** If `j` is the winner throughout `[a, a + ρ]`, some native focus event
in that window selects `j`. -/
theorem plateau_select (G : PhysicalGlobalData N n T Λ) {a : ℝ} (ha : 0 ≤ a) {j : Fin N}
    (hw : ∀ t ∈ Icc a (a + G.pause true), NativeWinner (focusGuard G t) (focusScore G t) j) :
    ∃ k t, G.event true k = some (t, j) ∧ t ∈ Icc a (a + G.pause true) := by
  classical
  set ρ := G.pause true
  have hρ : 0 < ρ := G.pause_pos true
  let Hn : ℝ≥0 := ⟨a + ρ, by linarith⟩
  set S := G.native (Hn : ℝ) true
  have hex : ∃ m, ¬ ∃ t i, (S.search m).event = some (t, i) ∧ t < a := by
    refine ⟨⌊a / ρ⌋₊ + 1, fun ⟨t, i, he, hta⟩ ↦ ?_⟩
    have hlow := native_event_time_lower S _ t i he
    have h1 : a / ρ < (⌊a / ρ⌋₊ + 1 : ℕ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : a < ((⌊a / ρ⌋₊ + 1 : ℕ) : ℝ) * ρ := by
      rwa [div_lt_iff₀ hρ] at h1
    linarith
  set m₀ := Nat.find hex
  have hm₀ := Nat.find_spec hex
  have hbefore : ∀ m < m₀, ∃ t i, (S.search m).event = some (t, i) ∧ t < a := fun m hm ↦
    not_not.mp (Nat.find_min hex hm)
  have hrel : S.release m₀ ≤ a ∨ (a < S.release m₀ ∧ S.release m₀ < a + ρ) := by
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · left; rw [h0, S.initial_release]; exact ha
    · obtain ⟨m, hm⟩ : ∃ m, m₀ = m + 1 := ⟨m₀ - 1, by omega⟩
      obtain ⟨t, i, he, hta⟩ := hbefore m (by omega)
      have hr := S.next_release m t i he
      rw [← hm] at hr
      rcases le_or_gt (S.release m₀) a with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by rw [hr]; linarith⟩
  have hHa : a ≤ (Hn : ℝ) := by change a ≤ a + ρ; linarith
  rcases hrel with hle | ⟨hgt, hlt⟩
  · have hqa : 0 ≤ focusGuard G a j := (hw a ⟨le_rfl, by linarith⟩).1
    cases he : (S.search m₀).event with
    | none =>
      exact absurd hqa (not_le.mpr ((S.search m₀).deferred he a ⟨hle, hHa⟩ j))
    | some p =>
      obtain ⟨t, l⟩ := p
      have hta : t ≤ a := by
        by_contra hlt'
        exact absurd hqa (not_le.mpr ((S.search m₀).earliest t l he a hle (lt_of_not_ge hlt') j))
      have hat : a ≤ t := by
        by_contra hlt'
        exact hm₀ ⟨t, l, he, lt_of_not_ge hlt'⟩
      have ht : t = a := le_antisymm hta hat
      subst ht
      have hl : l = j := nativeWinner_unique (wins_of_event S he) (hw t ⟨le_rfl, by linarith⟩)
      subst hl
      exact ⟨m₀, t, event_of_native G he, le_rfl, by linarith⟩
  · have hq : 0 ≤ focusGuard G (S.release m₀) j := (hw _ ⟨hgt.le, hlt.le⟩).1
    obtain ⟨l, he, hl⟩ := event_of_qualified S (by change S.release m₀ ≤ a + ρ; linarith) hq
    have hlj : l = j := nativeWinner_unique hl (hw _ ⟨hgt.le, hlt.le⟩)
    subst hlj
    exact ⟨m₀, S.release m₀, event_of_native G he, hgt.le, hlt.le⟩

/-- **Continuous eligibility.** If every content qualifies at every time, IV selects at exactly
`kρ` for every `k`, each time the qualifying winner there. -/
theorem eligible_events (G : PhysicalGlobalData N n T Λ)
    (hq : ∀ t, 0 ≤ t → ∀ j, 0 ≤ focusGuard G t j)
    (hne : Nonempty (Fin N)) (k : ℕ) :
    ∃ l, G.event true k = some (k * G.pause true, l) ∧
      NativeWinner (focusGuard G (k * G.pause true)) (focusScore G (k * G.pause true)) l := by
  set ρ := G.pause true
  have hρ : 0 < ρ := G.pause_pos true
  obtain ⟨j₀⟩ := hne
  let Hn : ℝ≥0 := ⟨k * ρ, by positivity⟩
  set S := G.native (Hn : ℝ) true
  have hrel : ∀ m, m ≤ k → S.release m = m * ρ ∧ ∃ l, (S.search m).event = some (m * ρ, l) ∧
      NativeWinner (focusGuard G (m * ρ)) (focusScore G (m * ρ)) l := by
    intro m
    induction m with
    | zero =>
      intro _
      have hr : S.release 0 = (0 : ℕ) * ρ := by rw [S.initial_release]; simp
      refine ⟨hr, ?_⟩
      obtain ⟨l, he, hl⟩ := event_of_qualified S (k := 0) (j := j₀)
        (by rw [hr]; change ((0 : ℕ) : ℝ) * ρ ≤ k * ρ; gcongr)
        (hq _ (by rw [hr]; simp) j₀)
      exact ⟨l, by rw [he, hr], by rw [← hr]; exact hl⟩
    | succ m ih =>
      intro hm
      obtain ⟨-, l, he, -⟩ := ih (by omega)
      have hr : S.release (m + 1) = ((m + 1 : ℕ) : ℝ) * ρ := by
        rw [S.next_release m _ _ he]; push_cast; ring
      refine ⟨hr, ?_⟩
      obtain ⟨l', he', hl'⟩ := event_of_qualified S (k := m + 1) (j := j₀)
        (by rw [hr]; change ((m + 1 : ℕ) : ℝ) * ρ ≤ k * ρ; gcongr)
        (hq _ (by rw [hr]; positivity) j₀)
      exact ⟨l', by rw [he', hr], by rw [← hr]; exact hl'⟩
  obtain ⟨-, l, he, hl⟩ := hrel k le_rfl
  exact ⟨l, event_of_native G he, hl⟩

end
end MindFormal.A1043LongRunAttention
