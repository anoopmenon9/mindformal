import MindFormal.Run.ResidualClockIdentity
set_option linter.style.header false

/-! Compact bounds for the retained native pulse and release durations. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {N : ℕ} {g v : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- The last selected event lies in the original closed horizon. -/
theorem last_native_time_le (S : NativeSchedule g v H ρ)
    (hn : nextIndex (nativeActionHistory S) ≠ 0) :
    ((nativeActionHistory S).val (nextIndex (nativeActionHistory S) - 1)).1 ≤ H := by
  obtain ⟨t, i, he⟩ := native_last_exists S hn
  have ht := (S.search _).attained t i he
  change (match (S.search (nextIndex (nativeActionHistory S) - 1)).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).1 ≤ H
  rw [he]
  exact ht.2.1

theorem native_release_le (S : NativeSchedule g v H ρ) (hH : 0 ≤ H) :
    RetainedClock.release ρ (nativeActionHistory S) ≤ H + ρ := by
  unfold RetainedClock.release
  split_ifs with hn
  · linarith [S.positive_pause]
  · linarith [last_native_time_le S hn]

/-- An entering release may be any finite duration; new releases use only
its native positive pause. No deterministic upper bound on the entering state is imposed. -/
theorem remaining_release_bound (S : NativeSchedule g v H ρ) (hH : 0 ≤ H) (enter : ℝ≥0) :
    remainingRelease H ρ enter (nativeActionHistory S) ≤ max enter ρ.toNNReal := by
  unfold remainingRelease
  apply Real.toNNReal_le_iff_le_coe.mpr
  simp only [NNReal.coe_max, Real.coe_toNNReal ρ S.positive_pause.le]
  have hr := native_release_le S hH
  have he := le_max_left (enter : ℝ) ρ
  have hp := le_max_right (enter : ℝ) ρ
  exact sub_le_iff_le_add.mpr (max_le (by linarith only [he, hH])
    (by linarith only [hr, hp]))

/-- The old pulse decays, while every newly selected pulse has its native duration. -/
theorem remaining_pulse_bound (S : NativeSchedule g v H ρ) (hH : 0 ≤ H)
    (enter : Fin N → ℝ≥0) (i : Fin N) :
    remainingPulse H ρ enter (nativeActionHistory S) i ≤ max (enter i) ρ.toNNReal := by
  unfold remainingPulse
  apply max_le
  · apply (Real.toNNReal_le_iff_le_coe).mpr
    have hh : (enter i : ℝ) ≤ (max (enter i) ρ.toNNReal : ℝ≥0) := by
      exact_mod_cast le_max_left (enter i) ρ.toNNReal
    linarith only [hh, hH]
  · split_ifs with hl
    · apply (Real.toNNReal_le_iff_le_coe).mpr
      have ht := last_native_time_le S hl.1
      have hh : ρ ≤ (max (enter i) ρ.toNNReal : ℝ≥0) := by
        have hh := le_max_right (enter i) ρ.toNNReal
        simpa only [Real.coe_toNNReal ρ S.positive_pause.le] using
          (show (ρ.toNNReal : ℝ) ≤ (max (enter i) ρ.toNNReal : ℝ≥0) by exact_mod_cast hh)
      linarith only [ht, hh]
    · exact bot_le

end
end MindFormal.A617Settling
