import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set

/-- AB1.11's strict release certificate preserves an entire native timed
record. The reference fires only at initial/refractory releases. At each
such release the compared guards qualify its winner and its score strictly
dominates every other qualified score. The reference's terminal interval
is strictly unqualified. These are read inequalities, not an assumed record
agreement; arbitrary changes of winner and both endpoint cases are retained. -/
theorem native_release_calendar {N : ℕ} {g f v w : ℝ → Fin N → ℝ} {H p : ℝ}
    (R : NativeSchedule g v H p) (S : NativeSchedule f w H p)
    (himmediate : ∀ k t i, (R.search k).event = some (t, i) → t = R.release k)
    (hwin : ∀ k t i, (R.search k).event = some (t, i) →
      0 ≤ f t i ∧ ∀ j, j ≠ i → 0 ≤ f t j → w t j < w t i)
    (hquiet : ∀ k, (R.search k).event = none →
      ∀ t ∈ Icc (R.release k) H, 0 ≤ t → ∀ i, f t i < 0) :
    ∀ k, (S.search k).event = (R.search k).event := by
  have compare (k : ℕ) (hr : S.release k = R.release k) (hr0 : 0 ≤ R.release k) :
      (S.search k).event = (R.search k).event := by
    cases he : (R.search k).event with
    | none =>
      cases hs : (S.search k).event with
      | none => rfl
      | some q =>
        have ha := (S.search k).attained q.1 q.2 hs
        exact False.elim ((not_le_of_gt (hquiet k he q.1
          ⟨hr ▸ ha.1, ha.2.1⟩ (hr0.trans (hr ▸ ha.1)) q.2)) ha.2.2)
    | some q =>
      obtain ⟨t, i⟩ := q
      have ht := himmediate k t i he
      have hH := ((R.search k).attained t i he).2.1
      obtain ⟨hi, hscore⟩ := hwin k t i he
      cases hs : (S.search k).event with
      | none =>
        exact False.elim ((not_le_of_gt ((S.search k).deferred hs t
          ⟨by rw [hr, ← ht], hH⟩ i)) hi)
      | some q =>
        obtain ⟨s, j⟩ := q
        have ha := (S.search k).attained s j hs
        have hts : t ≤ s := by simpa only [hr, ← ht] using ha.1
        have hst : s ≤ t := by
          by_contra hn
          exact (not_le_of_gt ((S.search k).earliest s j hs t
            (by rw [hr, ← ht]) (lt_of_not_ge hn) i)) hi
        have hst' : s = t := le_antisymm hst hts
        subst s
        have hji : j = i := by
          by_contra hn
          exact (not_le_of_gt (hscore j hn ha.2.2))
            ((S.search k).maximal t j hs i hi)
        rw [hji]
  intro k
  induction k with
  | zero =>
    exact compare 0 (S.initial_release.trans R.initial_release.symm)
      (by rw [R.initial_release])
  | succ k ih =>
    cases he : (R.search k).event with
    | none =>
      have hs : (S.search k).event = none := ih.trans he
      rw [S.terminal k hs, R.terminal k he]
    | some q =>
      have hs : (S.search k).event = some q := ih.trans he
      exact compare (k + 1)
        ((S.next_release k q.1 q.2 hs).trans (R.next_release k q.1 q.2 he).symm)
        (by rw [R.next_release k q.1 q.2 he]
            exact add_nonneg ((mul_nonneg (Nat.cast_nonneg k) R.positive_pause.le).trans
              (native_event_time_lower R k q.1 q.2 he)) R.positive_pause.le)

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The proposed history is computed by applying IV and V to the
continuous physical reference. Its validity and finite support are proved
by the native scheduler; no externally prescribed successful record enters. -/
def referenceCalendar (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, PhysicalState N n T Λ)) : ClockHistories N :=
  fun c ↦ ⟨nativeActionHistory (D.observe y c), nativeActionHistory_chronological _⟩

/-- AB1.11's deterministic native-event margins on a complete state
corridor. Both clocks use their actual guards, scores and pauses. There is
no restriction to one winner or a quiet calendar. The two universal state
conditions are local coefficient/read inequalities on the declared box. -/
structure ReleaseClearance (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, PhysicalState N n T Λ)) (δ : ℝ) : Prop where
  immediate : ∀ c k t i, ((D.observe y c).search k).event = some (t, i) →
    t = (D.observe y c).release k
  winner : ∀ c k t i, ((D.observe y c).search k).event = some (t, i) →
    ∀ ht : t ∈ Icc 0 H, ∀ z : PhysicalState N n T Λ,
      ‖z.val - (y ⟨t, ht⟩).val‖ < δ →
      0 < D.guard c z i ∧ ∀ j, j ≠ i → 0 ≤ D.guard c z j →
        D.score c z j < D.score c z i
  terminal : ∀ c k, ((D.observe y c).search k).event = none →
    ∀ t ∈ Icc ((D.observe y c).release k) H, ∀ ht : t ∈ Icc 0 H,
      ∀ z : PhysicalState N n T Λ, ‖z.val - (y ⟨t, ht⟩).val‖ < δ →
        ∀ i, D.guard c z i < 0

/-- The whole timed histories agree when the constructed response stays
inside the declared strict read margins. This is the event-locking step;
the corridor itself is derived separately from the original drivers. -/
theorem ReleaseClearance.histories {D : PhysicalCouplingData H N n T Λ}
    {y : C(HorizonTime H, PhysicalState N n T Λ)} {δ : ℝ}
    (C : ReleaseClearance D y δ) (x : C(HorizonTime H, PhysicalState N n T Λ))
    (hclose : ∀ t, ‖(x t).val - (y t).val‖ < δ) :
    referenceCalendar D x = referenceCalendar D y := by
  funext c
  apply Subtype.ext
  have he := native_release_calendar (D.observe y c) (D.observe x c)
    (C.immediate c) (fun k t i hi ↦ ?_) (fun k hk t ht ht0 i ↦ ?_)
  · apply Subtype.ext
    funext k
    simp only [referenceCalendar, nativeActionHistory, he]
  · have ht : t ∈ Icc 0 H := ⟨
        (mul_nonneg (Nat.cast_nonneg k) (D.pause_pos c).le).trans
          (native_event_time_lower (D.observe y c) k t i hi),
        ((D.observe y c).search k).attained t i hi |>.2.1⟩
    obtain ⟨hg, hs⟩ := C.winner c k t i hi ht (x ⟨t, ht⟩) (hclose _)
    change 0 ≤ D.guard c (x.IccExtend D.horizon_nonneg t) i ∧
      ∀ j, j ≠ i → 0 ≤ D.guard c (x.IccExtend D.horizon_nonneg t) j →
        D.score c (x.IccExtend D.horizon_nonneg t) j <
          D.score c (x.IccExtend D.horizon_nonneg t) i
    rw [show x.IccExtend D.horizon_nonneg t = x ⟨t, ht⟩ from
      Set.IccExtend_val D.horizon_nonneg x ⟨t, ht⟩]
    exact ⟨hg.le, hs⟩
  · have ht' : t ∈ Icc 0 H := ⟨ht0, ht.2⟩
    have hg := C.terminal c k hk t ht ht' (x ⟨t, ht'⟩) (hclose _) i
    change D.guard c (x.IccExtend D.horizon_nonneg t) i < 0
    rw [show x.IccExtend D.horizon_nonneg t = x ⟨t, ht'⟩ from
      Set.IccExtend_val D.horizon_nonneg x ⟨t, ht'⟩]
    exact hg

end
end MindFormal.A699Shared
