/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.CompanionAttention.NativeRace
import Mathlib.Order.Interval.Set.Nat
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact counts and joined native pulses after an actual first selection. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory

theorem repeated_release_records {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H ρ t₀ : ℝ}
    (S : NativeSchedule guard score H ρ) (i : Fin N)
    (first : (S.search 0).event = some (t₀, i))
    (events : ∀ m : ℕ, t₀ + (m : ℝ) * ρ ≤ H →
      (S.search m).event = some (t₀ + (m : ℝ) * ρ, i)) :
    {m : ℕ | ∃ t, (S.search m).event = some (t, i)}.ncard =
        1 + ⌊(H - t₀) / ρ⌋₊ ∧
      (∀ m t j, (S.search m).event = some (t, j) → j = i) ∧
      (∀ t ∈ Ico t₀ H, nativeFocusPulse S t i = 1) ∧
      (∫ t in t₀..H, nativeFocusPulse S t i) = H - t₀ := by
  have hp := S.positive_pause
  have htH := ((S.search 0).attained t₀ i first).2.1
  let M := ⌊(H - t₀) / ρ⌋₊
  have hM : t₀ + (M : ℝ) * ρ ≤ H := by
    have hf := Nat.floor_le (div_nonneg (sub_nonneg.mpr htH) hp.le)
    have hm := mul_le_mul_of_nonneg_right hf hp.le
    rw [div_mul_cancel₀ _ hp.ne'] at hm
    linarith
  have hnext : H < t₀ + ((M : ℝ) + 1) * ρ := by
    have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((H - t₀) / ρ)) hp
    rw [div_mul_cancel₀ _ hp.ne'] at hm
    linarith
  have hcap (m : ℕ) (t : ℝ) (j : Fin N) (he : (S.search m).event = some (t, j)) :
      m ≤ M := by
    by_contra! hm
    have hs := native_event_separated S hm (events M hM) he
    have ha := ((S.search m).attained t j he).2.1
    linarith
  have hmH (m : ℕ) (hm : m ≤ M) : t₀ + (m : ℝ) * ρ ≤ H := by
    have hc : (m : ℝ) ≤ M := by exact_mod_cast hm
    nlinarith
  have hset : {m : ℕ | ∃ t, (S.search m).event = some (t, i)} = Iic M := by
    ext m
    constructor
    · rintro ⟨t, he⟩
      exact hcap m t i he
    · intro hm
      exact ⟨_, events m (hmH m hm)⟩
  have hall (m : ℕ) (t : ℝ) (j : Fin N) (he : (S.search m).event = some (t, j)) :
      j = i := by
    have hh := Option.some.inj (he.symm.trans (events m (hmH m (hcap m t j he))))
    exact (Prod.ext_iff.mp hh).2
  have hpulse (t : ℝ) (ht : t ∈ Ico t₀ H) : nativeFocusPulse S t i = 1 := by
    let k := ⌊(t - t₀) / ρ⌋₊
    have hk : t₀ + (k : ℝ) * ρ ≤ t := by
      have hm := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hp.le)) hp.le
      rw [div_mul_cancel₀ _ hp.ne'] at hm
      linarith
    have hk' : t < t₀ + (k : ℝ) * ρ + ρ := by
      have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t - t₀) / ρ)) hp
      rw [div_mul_cancel₀ _ hp.ne'] at hm
      linarith
    exact ite_eq_left ⟨k, _, events k (hk.trans ht.2.le), hk, hk'⟩
  refine ⟨?_, hall, hpulse, ?_⟩
  · rw [hset, ncard_Iic_nat]
    exact Nat.add_comm _ _
  · calc
      (∫ t in t₀..H, nativeFocusPulse S t i) = ∫ _ in t₀..H, (1 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le htH (fun t ht ↦ hpulse t ⟨ht.1.le, ht.2⟩)
      _ = H - t₀ := by simp

end
end MindFormal.CompanionAttention
