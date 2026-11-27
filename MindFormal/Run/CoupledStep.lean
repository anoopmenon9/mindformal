import MindFormal.Run.CoupledPrefix
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- 02.12: counts after resolving both clocks at the one merged switch. -/
def CoupledPrefix.stepCount {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) : ℕ :=
  nativeAdvance (F.schedule P.history c) (P.count c) P.nextValue

/-- 02.12: both updated histories come from the same already determined
continuous path at the switch. No recomputation between simultaneous labels occurs. -/
def CoupledPrefix.stepHistory {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) : ClockHistories N := fun c ↦
  ⟨nativePrefixHistory (F.schedule P.history c) (P.stepCount c), nativePrefixHistory_valid _ _⟩

/-- 02.12: every accepted slot of the update is an actual event of the old
response. The old prefix is occupied, and a count is increased only by its
actual next event at the switch. This is the finite-record step of coupling. -/
theorem coupled_step_old_occupied {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) :
    ∀ k < P.stepCount c, ∃ p, ((F.schedule P.history c).search k).event = some p := by
  exact nativeAdvance_occupied _ _ _ (P.occupied c)

/-- 02.12: every accepted old-response event is at or before the chosen
switch. Earlier records are bounded by the old cursor and the newly accepted
ones occur at the switch itself; no advance-time inequality is a premise. -/
theorem coupled_step_old_times {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) :
    ∀ k < P.stepCount c, ∀ t i,
      ((F.schedule P.history c).search k).event = some (t, i) → t ≤ P.nextValue := by
  exact nativeAdvance_times _ _ _ (fun k hk t i he ↦
    (P.accepted_le c k hk t i he).trans (coupled_next_bounds P).1)

/-- 02.12: the new prescribed-record solution agrees with the old solution
through the switch. CoupledFlow supplies the independently proved strict-past
causality of the fixed-input solver. The two actual native insertions preserve
that past, so no path-matching or coupled compatibility conclusion is assumed. -/
theorem coupled_step_paths {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) :
    ∀ t : HorizonTime H, t ≤ P.nextTime → F.path P.history t = F.path P.stepHistory t := by
  apply F.causal P.history P.stepHistory P.nextTime
  intro c
  rw [P.records_eq c]
  exact (nativeAdvance_past (F.schedule P.history c) (P.count c) P.nextValue).symm

/-- 02.12: each updated finite record is precisely a prefix of the NEW
solution's own native schedule. This follows from strict-past path agreement
and native event locality, not a premise that the recomputed solution preserves
records. Both clocks and simultaneous fixed-priority selections are included. -/
theorem coupled_step_prefix {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) :
    (P.stepHistory c).val = nativePrefixHistory (F.schedule P.stepHistory c) (P.stepCount c) := by
  apply nativePrefixHistory_congr
  intro k hk
  obtain ⟨⟨t, i⟩, he⟩ := coupled_step_old_occupied P c k hk
  have ht := coupled_step_old_times P c k hk t i he
  have he' := coupled_schedule_transfer F P.history P.stepHistory P.nextTime
    (coupled_step_paths P) c k t i he ht
  exact he.trans he'.symm

/-- 02.12: after resolving a merged switch, the next native hit of either
clock is strictly later. New physical paths agree through the switch, a clock
which fired is refractory, and a clock which did not fire had no hit there.
Thus simultaneous resolution creates no repeated zero-time event. -/
theorem coupled_step_next_strict {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) :
    ∀ t i, ((F.schedule P.stepHistory c).search (P.stepCount c)).event = some (t, i) →
      P.nextValue < t := by
  intro t i he
  by_contra hn
  have hta : t ≤ P.nextValue := le_of_not_gt hn
  have he' := coupled_schedule_transfer F P.stepHistory P.history P.nextTime
    (fun t ht ↦ (coupled_step_paths P t ht).symm) c _ t i he hta
  change ((F.schedule P.history c).search
    (nativeAdvance (F.schedule P.history c) (P.count c) P.nextValue)).event = some (t, i) at he'
  unfold nativeAdvance at he'
  by_cases h : ∃ j, ((F.schedule P.history c).search (P.count c)).event =
      some (P.nextValue, j)
  · rw [ite_eq_left h] at he'
    obtain ⟨j, hj⟩ := h
    have hsep := native_event_separated (F.schedule P.history c)
      (Nat.lt_succ_self _) hj he'
    linarith [F.pause_pos c]
  · rw [ite_eq_right h] at he'
    have hnext := coupled_next_le_hit P c
    have ht : P.nextValue ≤ t := by simpa [nativeHitTime, he'] using hnext
    have htime := le_antisymm ht hta
    exact h ⟨i, by simpa [htime] using he'⟩

/-- 02.12: one complete merged step. The old path supplies both searches,
the native updates supply the histories, and the fixed-input solver supplies
the continuation. All accepted-prefix invariants are proved below. -/
def CoupledPrefix.step {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) : CoupledPrefix F where
  history := P.stepHistory
  count := P.stepCount
  time := P.nextTime
  records_eq := coupled_step_prefix P
  occupied := by
    intro c k hk
    obtain ⟨⟨t, i⟩, he⟩ := coupled_step_old_occupied P c k hk
    exact ⟨(t, i), coupled_schedule_transfer F P.history P.stepHistory P.nextTime
      (coupled_step_paths P) c k t i he (coupled_step_old_times P c k hk t i he)⟩
  accepted_le := by
    intro c k hk t i he
    obtain ⟨⟨u, j⟩, hu⟩ := coupled_step_old_occupied P c k hk
    have hle := coupled_step_old_times P c k hk u j hu
    have hu' := coupled_schedule_transfer F P.history P.stepHistory P.nextTime
      (coupled_step_paths P) c k u j hu hle
    have ht := congrArg Prod.fst (Option.some.inj (he.symm.trans hu'))
    exact ht.le.trans hle
  next_ge := fun c t i he ↦ (coupled_step_next_strict P c t i he).le

end
end MindFormal
