import MindFormal.Run.FiniteClockFlow
set_option linter.style.header false

namespace MindFormal.FiniteClocks
noncomputable section
open Set
attribute [local instance] Classical.propDecidable
variable {K : Type*} [Finite K] [Nonempty K]

omit [Nonempty K] in
/-- Native consistency determines all records uniquely. A first differing
hit would have identical strict past, continuous state, guard, and priority
read in both solutions. This works for any finite number of native clocks. -/
theorem finite_history_unique {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) (h k : Histories K N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    (hk : ∀ c, (k c).val = nativeActionHistory (F.schedule k c)) : h = k := by
  let events (c : K) (j : ℕ) := ((F.schedule h c).search j).event
  let other (c : K) (j : ℕ) := ((F.schedule k c).search j).event
  have hevents : ∀ c j, events c j = other c j := by
    by_contra hn
    push Not at hn
    obtain ⟨c, j, hj⟩ := hn
    let diffs : Set ℝ := {t | ∃ c j, events c j ≠ other c j ∧
      ∃ i, events c j = some (t, i) ∨ other c j = some (t, i)}
    have hfin : diffs.Finite := by
      have hf (c : K) := (native_event_times_finite (F.schedule h c)).union
        (native_event_times_finite (F.schedule k c))
      apply (Set.finite_iUnion hf).subset
      rintro t ⟨c, j, _, i, he⟩
      exact Set.mem_iUnion.mpr ⟨c,
        he.imp (fun he ↦ ⟨j, i, he⟩) (fun he ↦ ⟨j, i, he⟩)⟩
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
    · have he' := finite_schedule_transfer F h k ⟨a, hbound⟩ hpath c j a i he le_rfl
      exact hbad (he.trans he'.symm)
    · have he' := finite_schedule_transfer F k h ⟨a, hbound⟩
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

/-- The causal prescribed-history solver has exactly one native assembly. -/
theorem finite_assembly_unique {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) :
    ∃! h : Histories K N, ∀ c,
      (h c).val = nativeActionHistory (F.schedule h c) := by
  obtain ⟨h, hh⟩ := finite_assembly F
  exact ⟨h, hh, fun k hk ↦ finite_history_unique F k h hk hh⟩

/-- The native record family selected from the constructed unique assembly. -/
def Flow.history {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) : Histories K N :=
  Classical.choose (finite_assembly_unique F)

/-- The selected record family is the path's own native record. -/
theorem finite_history_spec {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) (c : K) :
    (F.history c).val = nativeActionHistory (F.schedule F.history c) :=
  (Classical.choose_spec (finite_assembly_unique F)).1 c

end
end MindFormal.FiniteClocks
