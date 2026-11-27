import MindFormal.Run.A630TwoRaces.NativePulse
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- Between the first native focus and its refractory release, the actual
mode is exactly that first label's unit pulse. Later records are excluded
by native event separation, rather than by an assigned pulse premise. -/
theorem rawMode_first_pulse (a : A) (H : ℝ≥0) (ω : Ω)
    (hr : r.release a ω true = 0) (hrem : ∀ i, r.pulseRemaining a ω i = 0)
    {F : ℝ} {w : Fin (N a)}
    (hit : (firstSearch r H ω a true hr).event = some (F, w))
    {t : ℝ≥0} (ht : t ≤ H) (hFt : F ≤ t)
    (hwidth : (t : ℝ) < F + (r.member a).pause true) :
    r.rawMode t ω a = fun i ↦ if i = w then 1 else 0 := by
  let S := r.nativeSchedule H ω a true
  have h0 : (S.search 0).event = some (F, w) := by
    change (r.nativeSearch H ω a true 0).event = some (F, w)
    rwa [← firstSearch_event r H ω a true hr]
  have hrecord (k : ℕ) : (r.records H ω a true).val.val k =
      match (S.search k).event with
      | none => emptyActionSlot (Fin (N a)) | some p => (p.1, Sum.inl p.2) :=
    r.native_record_slot H ω a true k
  rw [r.rawMode_horizon ht ω]
  funext i
  have hhist : (∃ k, ((r.records H ω a true).val.val k).2 = Sum.inl i ∧
      ((r.records H ω a true).val.val k).1 ≤ (t : ℝ) ∧
      (t : ℝ) < ((r.records H ω a true).val.val k).1 + (r.member a).pause true) ↔
      i = w := by
    constructor
    · rintro ⟨k, hl, hk, _⟩
      cases he : (S.search k).event with
      | none => rw [hrecord k, he] at hl; cases hl
      | some p =>
        rw [hrecord k, he] at hl hk
        simp only [Sum.inl.injEq] at hl
        by_cases hz : k = 0
        · subst k
          rw [h0] at he
          have hp := Option.some.inj he
          exact hl.symm.trans (congrArg Prod.snd hp).symm
        · have hs := native_event_separated S (Nat.pos_of_ne_zero hz) h0 he
          exact False.elim (not_lt_of_ge (hs.trans hk) hwidth)
    · rintro rfl
      exact ⟨0, by rw [hrecord 0, h0],
        by simpa only [hrecord 0, h0] using hFt,
        by simpa only [hrecord 0, h0] using hwidth⟩
  simp only [residualPulse, hrem i, NNReal.coe_zero, not_lt.mpr t.coe_nonneg,
    ite_false, historyPulse, hhist]
  split_ifs <;> norm_num

end
end MindFormal.A630TwoRaces
