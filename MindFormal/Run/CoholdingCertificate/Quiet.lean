import MindFormal.Run.AccessibleOutcome.FirstEvent
set_option linter.style.header false

/-! The native empty-record transfer needed by a finite coholding calendar.
Both clocks are included, and no quiet actual history is an input. -/

namespace MindFormal.CoholdingCertificate
noncomputable section
open Set
open AccessibleOutcome

/-- CT1 C7: strict clearance of both native guards on the empty-record
response excludes every actual native event on the complete finite horizon.
The proof selects the earliest actual event, transfers its prefix by strict
past causality, and contradicts native attainment at that same endpoint. -/
theorem no_event_from_empty {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    (hq : ∀ t ∈ Icc 0 H, ∀ c j,
      F.guard c ((F.path (emptyClocks N)).IccExtend F.horizon_nonneg t) j < 0) :
    ∀ c k, ((F.schedule h c).search k).event = none := by
  intro c k
  cases he : ((F.schedule h c).search k).event with
  | none => rfl
  | some q =>
    exfalso
    let A : Set ℝ := {a | ∃ d l j, ((F.schedule h d).search l).event = some (a, j)}
    have hfin : A.Finite := by
      exact ((native_event_times_finite (F.schedule h false)).union
        (native_event_times_finite (F.schedule h true))).subset (by
          rintro a ⟨d, l, j, hd⟩
          cases d
          · exact Or.inl ⟨l, j, hd⟩
          · exact Or.inr ⟨l, j, hd⟩)
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image A id hfin ⟨q.1, c, k, q.2, he⟩
    obtain ⟨d, l, j, hd⟩ := ha
    have ha0 : 0 ≤ a := (mul_nonneg (Nat.cast_nonneg l) (F.pause_pos d).le).trans
      (native_event_time_lower (F.schedule h d) l a j hd)
    have haH : a ≤ H := ((F.schedule h d).search l).attained a j hd |>.2.1
    have hpath : ∀ u : HorizonTime H, u ≤ (⟨a, ha0, haH⟩ : HorizonTime H) →
        F.path h u = F.path (emptyClocks N) u := by
      apply F.causal
      intro b
      rw [hh b]
      exact past_empty _ (fun l t j ht ↦ hmin t ⟨b, l, j, ht⟩)
    have ht := coupled_schedule_transfer F h (emptyClocks N) ⟨a, ha0, haH⟩
      hpath d l a j hd le_rfl
    have hqualified := ((F.schedule (emptyClocks N) d).search l).attained a j ht |>.2.2
    exact (not_le_of_gt (hq a ⟨ha0, haH⟩ d j)) hqualified

/-- CT1 C7: after excluding native events rather than prescribing their
absence, causality identifies the whole actual path with the empty-record
response, including the inclusive terminal time. -/
theorem path_eq_empty {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    (hq : ∀ t ∈ Icc 0 H, ∀ c j,
      F.guard c ((F.path (emptyClocks N)).IccExtend F.horizon_nonneg t) j < 0) :
    F.path h = F.path (emptyClocks N) := by
  have hnone := no_event_from_empty F h hh hq
  have hpast : ∀ b, actionPast H (h b).val =
      actionPast H ((emptyClocks N) b).val := by
    intro b
    rw [hh b]
    apply past_empty
    intro k t j ht
    rw [hnone b k] at ht
    contradiction
  ext t
  exact F.causal h (emptyClocks N) ⟨H, F.horizon_nonneg, le_rfl⟩ hpast
    t t.property.2

end
end MindFormal.CoholdingCertificate
