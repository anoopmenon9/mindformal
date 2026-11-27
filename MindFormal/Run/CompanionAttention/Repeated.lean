/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.NativeClock
import MindFormal.Equations.CompanionAttention.RepeatedExposure

/-! V4, proved on the experiment's literal native focus records and raw pulses. -/
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_repeated_examination (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ t₀ : ℝ,
      ((nativeClock E a H ω true).search 0).event = some (t₀, i) →
      (E.observed.pulseRemaining a ω i : ℝ) ≤ t₀ →
      (∀ m : ℕ, 0 < m → t₀ + (m : ℝ) * (E.observed.member a).pause true ≤ H →
        (∀ k < m, ((nativeClock E a H ω true).search k).event =
          some (t₀ + (k : ℝ) * (E.observed.member a).pause true, i)) →
        (E.observed.member a).reads.awarenessBar ≤
          mindActivity (E.observed.path a
            (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ω) i ∧
        (E.observed.member a).reads.attentionBar ≤ nativeScore E a ω i
          (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ∧
        ∀ j, j ≠ i → (E.observed.member a).reads.awarenessBar ≤
          mindActivity (E.observed.path a
            (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ω) j →
          nativeScore E a ω j
            (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal <
          nativeScore E a ω i
            (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal) →
      (∀ m : ℕ, t₀ + (m : ℝ) * (E.observed.member a).pause true ≤ H →
        ((nativeClock E a H ω true).search m).event =
          some (t₀ + (m : ℝ) * (E.observed.member a).pause true, i)) ∧
      nativeSelectionCount E a H ω i =
        1 + ⌊((H : ℝ) - t₀) / (E.observed.member a).pause true⌋₊ ∧
      (∀ j, j ≠ i → nativeSelectionCount E a H ω j = 0) ∧
      (∫ t in t₀..(H : ℝ), E.observed.rawMode t.toNNReal ω a i) = (H : ℝ) - t₀ := by
  filter_upwards [native_guard_actual E] with ω hg t₀ first hrem step
  let S := nativeClock E a H ω true
  have hp := S.positive_pause
  have hfirst := (S.search 0).attained t₀ i first
  have ht0 : 0 ≤ t₀ := by simpa using native_event_time_lower S 0 t₀ i first
  have hstart : (E.observed.release a ω true : ℝ) ≤ t₀ := by
    have hq := hfirst.2.2
    rw [native_clock_guard E a H ω t₀ ⟨ht0, hfirst.2.1⟩] at hq
    exact sub_nonneg.mp (le_min_iff.mp hq).2
  have hev := repeated_native_releases S i first (fun m hm hH prev ↦ by
    have ht : t₀ + (m : ℝ) * (E.observed.member a).pause true ∈ Icc (0 : ℝ) H :=
      ⟨by positivity, hH⟩
    obtain ⟨ha, hi, hw⟩ := step m hm hH prev
    constructor
    · rw [native_clock_guard E a H ω _ ht, hg]
      exact le_min (le_min (sub_nonneg.mpr ha) (sub_nonneg.mpr hi))
        (by have hh := mul_nonneg (Nat.cast_nonneg m) hp.le; linarith)
    · intro j hj hq
      rw [native_clock_guard E a H ω _ ht, hg] at hq
      rw [native_clock_score E a H ω _ ht, native_clock_score E a H ω _ ht]
      exact hw j hj (sub_nonneg.mp (le_min_iff.mp (le_min_iff.mp hq).1).1))
  obtain ⟨hc, hall, hq, _⟩ := repeated_release_records S i first hev
  refine ⟨hev, ?_, ?_, ?_⟩
  · rw [native_clock_count]
    exact hc
  · intro j hj
    rw [native_clock_count]
    have hempty : {k : ℕ | ∃ t, (S.search k).event = some (t, j)} = ∅ := by
      ext k
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨t, he⟩
      exact hj (hall k t j he)
    rw [hempty, ncard_empty]
  · calc
      (∫ t in t₀..(H : ℝ), E.observed.rawMode t.toNNReal ω a i) =
          ∫ _ in t₀..(H : ℝ), (1 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hfirst.2.1
        intro t ht
        dsimp only
        have htn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (ht0.trans ht.1.le)
        rw [native_clock_pulse E a H ω i t.toNNReal
          (by exact_mod_cast (show (t.toNNReal : ℝ) ≤ H by simpa only [htn] using ht.2.le))
          (by exact_mod_cast (show (E.observed.pulseRemaining a ω i : ℝ) ≤ t.toNNReal by
            simpa only [htn] using hrem.trans ht.1.le)), htn]
        exact hq t ⟨ht.1.le, ht.2⟩
      _ = (H : ℝ) - t₀ := by simp

end
end MindFormal.CompanionAttention
