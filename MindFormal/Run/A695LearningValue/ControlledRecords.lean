import MindFormal.Run.A695LearningValue.ControlledHeld

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- Events beyond the last refractory release are censored, so the
release identities determine the entire record, including every absence. -/
theorem native_schedule_fixed_record {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (S : NativeSchedule guard score H pause) (hH : 0 ≤ H) (j : Fin N)
    (held : ∀ m : ℕ, (m : ℝ) * pause ≤ H →
      (S.search m).event = some ((m : ℝ) * pause,j)) :
    ∀ m : ℕ, (S.search m).event =
      if (m : ℝ) * pause ≤ H then some ((m : ℝ) * pause,j) else none := by
  intro m
  by_cases hm : (m : ℝ) * pause ≤ H
  · rw [ite_eq_left hm,held m hm]
  rw [ite_eq_right hm]
  cases he : (S.search m).event with
  | none => rfl
  | some p =>
    obtain ⟨t,i⟩ := p
    have hp := S.positive_pause
    let l := ⌊H / pause⌋₊
    have hl : (l : ℝ) * pause ≤ H := by
      have h := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg hH hp.le)) hp.le
      simpa only [div_mul_cancel₀ H hp.ne',l] using h
    have hnext : H < (l : ℝ) * pause + pause := by
      have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (H / pause)) hp
      rw [div_mul_cancel₀ H hp.ne'] at h
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,l] using h
    have hlm : l < m := by
      by_contra h
      have hm' := mul_le_mul_of_nonneg_right
        (show (m : ℝ) ≤ l from by exact_mod_cast not_lt.mp h) hp.le
      exact hm (hm'.trans hl)
    have hs := native_event_separated S hlm (held l hl) he
    have ht := ((S.search m).attained t i he).2.1
    linarith

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A singleton qualifying guard on the whole compared path determines
the complete native focus or action record, at its own refractory period. -/
theorem native_record_of_single_guard (G : PhysicalGlobalData N n T Λ) {H : ℝ≥0}
    (c : Bool) (j : Fin N)
    (guards : ∀ t ∈ Icc 0 (H : ℝ),
      0 ≤ G.reads.guards c (G.realPath t) j ∧
        ∀ i, i ≠ j → G.reads.guards c (G.realPath t) i < 0) :
    ∀ m : ℕ, ((G.native H c).search m).event =
      if (m : ℝ) * G.pause c ≤ H then some ((m : ℝ) * G.pause c,j) else none := by
  apply native_schedule_fixed_record (G.native H c) H.coe_nonneg j
  apply native_schedule_held
  intro m hm _
  exact guards _ ⟨mul_nonneg (Nat.cast_nonneg m) (G.pause_pos c).le,hm⟩

end
end MindFormal.A695LearningValue
