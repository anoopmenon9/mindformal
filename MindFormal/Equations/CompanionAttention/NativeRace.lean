/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.NativeRecursion

/-! First-event and release induction, using the actual score maximizer. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set

theorem search_selects_by {N : ℕ} {guard score : ℝ → Fin N → ℝ} {r H d : ℝ}
    (S : NativeSearch guard score r H) (i : Fin N) (hr : r ≤ d) (hd : d ≤ H)
    (hi : 0 ≤ guard d i)
    (rivals : ∀ t ∈ Icc r d, ∀ j, j ≠ i → guard t j < 0) :
    ∃ t ∈ Icc r d, S.event = some (t, i) := by
  cases he : S.event with
  | none => exact False.elim ((not_lt_of_ge hi) (S.deferred he d ⟨hr, hd⟩ i))
  | some p =>
    obtain ⟨t, j⟩ := p
    have ha := S.attained t j he
    have htd : t ≤ d := by
      by_contra! h
      exact (not_lt_of_ge hi) (S.earliest t j he d hr h i)
    have hj : j = i := by
      by_contra h
      exact (not_lt_of_ge ha.2.2) (rivals t ⟨ha.1, htd⟩ j h)
    exact ⟨t, ⟨ha.1, htd⟩, by simp only [hj]⟩

theorem search_at_release {N : ℕ} {guard score : ℝ → Fin N → ℝ} {r H : ℝ}
    (S : NativeSearch guard score r H) (i : Fin N) (hr : r ≤ H)
    (hi : 0 ≤ guard r i)
    (wins : ∀ j, j ≠ i → 0 ≤ guard r j → score r j < score r i) :
    S.event = some (r, i) := by
  cases he : S.event with
  | none => exact False.elim ((not_lt_of_ge hi) (S.deferred he r ⟨le_rfl, hr⟩ i))
  | some p =>
    obtain ⟨t, j⟩ := p
    have ha := S.attained t j he
    have ht : t = r := by
      apply le_antisymm _ ha.1
      by_contra! h
      exact (not_lt_of_ge hi) (S.earliest t j he r le_rfl h i)
    subst t
    have hj : j = i := by
      by_contra h
      exact (not_lt_of_ge (S.maximal r j he i hi)) (wins j h ha.2.2)
    simp only [hj]

theorem search_selects_by_before {N : ℕ} {guard score : ℝ → Fin N → ℝ} {r H d : ℝ}
    (S : NativeSearch guard score r H) (i : Fin N) (hr : r ≤ d) (hd : d ≤ H)
    (hi : (∀ t j, S.event = some (t, j) → d ≤ t) → 0 ≤ guard d i)
    (rivals : ∀ t ∈ Icc r d,
      (∀ u j, S.event = some (u, j) → t ≤ u) →
      ∀ j, j ≠ i → guard t j < 0) :
    ∃ t ∈ Icc r d, S.event = some (t, i) := by
  cases he : S.event with
  | none =>
    have hq := hi (by intro t j ht; simp only [he, reduceCtorEq] at ht)
    exact False.elim ((not_lt_of_ge hq) (S.deferred he d ⟨hr, hd⟩ i))
  | some p =>
    obtain ⟨t, j⟩ := p
    have ha := S.attained t j he
    have hbefore : ∀ u l, S.event = some (u, l) → t ≤ u := by
      intro u l hu
      have hh := Option.some.inj (he.symm.trans hu)
      exact (Prod.ext_iff.mp hh).1.le
    have htd : t ≤ d := by
      by_contra! h
      have hq := hi (fun u l hu ↦ h.le.trans (hbefore u l hu))
      exact (not_lt_of_ge hq) (S.earliest t j he d hr h i)
    have hj : j = i := by
      by_contra h
      exact (not_lt_of_ge ha.2.2) (rivals t ⟨ha.1, htd⟩ hbefore j h)
    exact ⟨t, ⟨ha.1, htd⟩, by simp only [hj]⟩

theorem repeated_native_releases {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H ρ t₀ : ℝ}
    (S : NativeSchedule guard score H ρ) (i : Fin N)
    (first : (S.search 0).event = some (t₀, i))
    (step : ∀ m : ℕ, 0 < m → t₀ + (m : ℝ) * ρ ≤ H →
      (∀ k < m, (S.search k).event = some (t₀ + (k : ℝ) * ρ, i)) →
      0 ≤ guard (t₀ + (m : ℝ) * ρ) i ∧
      ∀ j, j ≠ i → 0 ≤ guard (t₀ + (m : ℝ) * ρ) j →
        score (t₀ + (m : ℝ) * ρ) j < score (t₀ + (m : ℝ) * ρ) i) :
    ∀ m : ℕ, t₀ + (m : ℝ) * ρ ≤ H →
      (S.search m).event = some (t₀ + (m : ℝ) * ρ, i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hz : m = 0
    · subst m
      simpa using first
    have hprev (k : ℕ) (hk : k < m) :
        (S.search k).event = some (t₀ + (k : ℝ) * ρ, i) := by
      apply ih k hk
      have hcast : (k : ℝ) ≤ m := by exact_mod_cast hk.le
      nlinarith [S.positive_pause]
    obtain ⟨hj, hw⟩ := step m (Nat.pos_of_ne_zero hz) hm hprev
    have hrel : S.release m = t₀ + (m : ℝ) * ρ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [S.next_release k _ i (hprev k (Nat.lt_succ_self k))]
      push_cast
      ring
    rw [← hrel] at hj hw hm ⊢
    exact search_at_release (S.search m) i hm hj hw

end
end MindFormal.CompanionAttention
