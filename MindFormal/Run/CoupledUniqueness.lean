import MindFormal.Run.CoupledAssembly
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- 02.12: a native schedule has finitely many event times, for finite
labels and its positive refractory pause. The proved count cap supplies the
finite index range; no finite-event assumption is added. This is pathwise
and applies to the constant-additive coupled construction. -/
theorem native_event_times_finite {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) :
    {t : ℝ | ∃ k i, (s.search k).event = some (t, i)}.Finite := by
  apply (Set.finite_range (fun k : Fin (⌊H / pause⌋₊ + 1) ↦
    nativeHitTime (s.search k))).subset
  rintro t ⟨k, i, he⟩
  refine ⟨⟨k, by have := native_event_index_cap s he; omega⟩, ?_⟩
  simp [nativeHitTime, he]

/-- 02.12: two native histories have the same strict past at a whenever
every event strictly before a transfers in both directions at its original
slot. Labels, guards, scores, horizons and pauses may differ. No history
equality or coupled solution is assumed by this algebraic result. -/
theorem native_history_past_congr {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H K pause pause' a : ℝ} (s : NativeSchedule g v H pause)
    (s' : NativeSchedule f w K pause')
    (hl : ∀ k t i, (s.search k).event = some (t, i) → t < a →
      (s'.search k).event = some (t, i))
    (hr : ∀ k t i, (s'.search k).event = some (t, i) → t < a →
      (s.search k).event = some (t, i)) :
    actionPast a (nativeActionHistory s) = actionPast a (nativeActionHistory s') := by
  apply Subtype.ext
  funext k
  cases he : (s.search k).event with
  | none =>
    cases he' : (s'.search k).event with
    | none => simp [actionPast, nativeActionHistory, he, he']
    | some p =>
      have ht : ¬p.1 < a := fun ht ↦ by
        have hh := hr k p.1 p.2 he' ht
        rw [he] at hh
        contradiction
      simp [actionPast, nativeActionHistory, he, he', ht, emptyActionSlot]
  | some p =>
    by_cases ht : p.1 < a
    · have he' := hl k p.1 p.2 he ht
      simp [actionPast, nativeActionHistory, he, he']
    · cases he' : (s'.search k).event with
      | none => simp [actionPast, nativeActionHistory, he, he', ht, emptyActionSlot]
      | some q =>
        have ht' : ¬q.1 < a := fun hq ↦ by
          have hpq := Option.some.inj (he.symm.trans (hr k q.1 q.2 he' hq))
          exact ht (hpq ▸ hq)
        simp [actionPast, nativeActionHistory, he, he', ht, ht']

/-- 02.12: any two self-consistent native history pairs of a causal
CoupledFlow are equal. The only flow premises are nonnegative H, finite
labels, positive pauses, continuous guards and prescribed response paths,
and strict-past response causality. Both histories obey their own state-based
native rules. Induction by the earliest differing event forces identical
strict pasts, states, hit times and priority labels; no cross-run agreement
is assumed. The physical instance uses constant additive amplitudes. -/
theorem coupled_history_unique {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h k : ClockHistories N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    (hk : ∀ c, (k c).val = nativeActionHistory (F.schedule k c)) : h = k := by
  let events (c : Bool) (j : ℕ) := ((F.schedule h c).search j).event
  let other (c : Bool) (j : ℕ) := ((F.schedule k c).search j).event
  have hevents : ∀ c j, events c j = other c j := by
    by_contra hn
    push Not at hn
    obtain ⟨c, j, hj⟩ := hn
    let diffs : Set ℝ := {t | ∃ c j, events c j ≠ other c j ∧
      ∃ i, events c j = some (t, i) ∨ other c j = some (t, i)}
    have hfin : diffs.Finite := by
      have hf (c : Bool) := (native_event_times_finite (F.schedule h c)).union
        (native_event_times_finite (F.schedule k c))
      apply ((hf false).union (hf true)).subset
      rintro t ⟨c, j, _, i, he⟩
      cases c
      · left
        exact he.imp (fun he ↦ ⟨j, i, he⟩) (fun he ↦ ⟨j, i, he⟩)
      · right
        exact he.imp (fun he ↦ ⟨j, i, he⟩) (fun he ↦ ⟨j, i, he⟩)
    have hne : diffs.Nonempty := by
      cases hl : events c j with
      | some p => exact ⟨p.1, c, j, hj, p.2, Or.inl hl⟩
      | none =>
        cases hr : other c j with
        | none => exact (hj (hl.trans hr.symm)).elim
        | some p => exact ⟨p.1, c, j, hj, p.2, Or.inr hr⟩
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image diffs id hfin hne
    have hbound : a ∈ Icc 0 H := by
      obtain ⟨c, j, _, i, he | he⟩ := ha
      · exact ⟨(mul_nonneg (Nat.cast_nonneg j) (F.pause_pos c).le).trans
          (native_event_time_lower (F.schedule h c) j a i he),
          ((F.schedule h c).search j).attained a i he |>.2.1⟩
      · exact ⟨(mul_nonneg (Nat.cast_nonneg j) (F.pause_pos c).le).trans
          (native_event_time_lower (F.schedule k c) j a i he),
          ((F.schedule k c).search j).attained a i he |>.2.1⟩
    have hl : ∀ c j t i, events c j = some (t, i) → t < a →
        other c j = some (t, i) := by
      intro c j t i he ht
      by_contra hbad
      have hdiff : events c j ≠ other c j := fun heq ↦ hbad (heq ▸ he)
      exact (not_le_of_gt ht) (hmin t ⟨c, j, hdiff, i, Or.inl he⟩)
    have hr : ∀ c j t i, other c j = some (t, i) → t < a →
        events c j = some (t, i) := by
      intro c j t i he ht
      by_contra hbad
      have hdiff : events c j ≠ other c j := fun heq ↦ hbad (heq.symm ▸ he)
      exact (not_le_of_gt ht) (hmin t ⟨c, j, hdiff, i, Or.inr he⟩)
    have hpast : ∀ c, actionPast a (h c).val = actionPast a (k c).val := by
      intro c
      rw [hh c, hk c]
      exact native_history_past_congr _ _ (hl c) (hr c)
    have hpath := F.causal h k ⟨a, hbound⟩ hpast
    obtain ⟨c, j, hbad, i, he | he⟩ := ha
    · have he' := coupled_schedule_transfer F h k ⟨a, hbound⟩ hpath c j a i he le_rfl
      exact hbad (he.trans he'.symm)
    · have he' := coupled_schedule_transfer F k h ⟨a, hbound⟩
        (fun t ht ↦ (hpath t ht).symm) c j a i he le_rfl
      exact hbad (he'.trans he.symm)
  funext c
  apply Subtype.ext
  rw [hh c, hk c]
  apply Subtype.ext
  funext j
  have he := hevents c j
  dsimp only [events, other] at he
  simp only [nativeActionHistory, he]

/-- 02.12: the finite merged induction supplies exactly one native
history pair for a causal CoupledFlow. Nonnegative H, finite labels, positive
pauses, continuous guards/responses and strict-past solver causality suffice.
Existence is the terminating construction, uniqueness the event comparison;
no coupled fixed point is supplied. Constant additive noise is its physical
application, not an extra algebraic premise here. -/
theorem coupled_assembly_unique {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) :
    ∃! h : ClockHistories N, ∀ c,
      (h c).val = nativeActionHistory (F.schedule h c) := by
  obtain ⟨n, _, _, _, hr, _⟩ := coupled_assembly F
  exact ⟨(F.iterate n).history, hr, fun h hh ↦ coupled_history_unique F _ _ hh hr⟩

end
end MindFormal
