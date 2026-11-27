import MindFormal.Run.A630TwoRaces.Paths
import MindFormal.Run.CoupledUniqueness
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

variable {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]

/-- Change one native clock, retaining the same causal response to every
prescribed history. This does not assume equality of endogenous histories
or paths; those are compared below by the earliest differing event. -/
def alterClock (F : CoupledFlow H N E) (c : Bool) (p : ℝ) (hp : 0 < p)
    (g : C(E, Fin N → ℝ)) (v : E → Fin N → ℝ) : CoupledFlow H N E where
  horizon_nonneg := F.horizon_nonneg
  pause := fun k ↦ if k = c then p else F.pause k
  pause_pos := by
    intro k
    split_ifs
    · exact hp
    · exact F.pause_pos k
  guard := fun k ↦ if k = c then g else F.guard k
  score := fun k ↦ if k = c then v else F.score k
  path := F.path
  causal := F.causal

theorem alterClock_other (F : CoupledFlow H N E) (c : Bool) (p : ℝ) (hp : 0 < p)
    (g : C(E, Fin N → ℝ)) (v : E → Fin N → ℝ) (h : ClockHistories N)
    {k : Bool} (hk : k ≠ c) (j : ℕ) :
    (((alterClock F c p hp g v).schedule h k).search j).event =
      ((F.schedule h k).search j).event := by
  cases c <;> cases k <;> simp_all [CoupledFlow.schedule, alterClock]

def initialSearch {g v : ℝ → Fin N → ℝ} {p : ℝ}
    (S : NativeSchedule g v H p) : NativeSearch g v 0 H :=
  (S.search 0).reindex rfl rfl S.initial_release

theorem initialSearch_event {g v : ℝ → Fin N → ℝ} {p : ℝ}
    (S : NativeSchedule g v H p) : (initialSearch S).event = (S.search 0).event :=
  NativeSearch.reindex_event _ _ _ _

theorem initial_event_le {g v : ℝ → Fin N → ℝ} {p t : ℝ}
    (S : NativeSchedule g v H p) (j : ℕ) (i : Fin N)
    (he : (S.search j).event = some (t, i)) :
    ∃ s l, (S.search 0).event = some (s, l) ∧ s ≤ t := by
  induction j generalizing t i with
  | zero => exact ⟨t, i, he, le_rfl⟩
  | succ j ih =>
    cases hprev : (S.search j).event with
    | none => simp [S.terminal j hprev] at he
    | some q =>
      obtain ⟨s, l, hs, hsq⟩ := ih q.2 hprev
      have htime := (S.search (j+1)).attained t i he |>.1
      rw [S.next_release j q.1 q.2 hprev] at htime
      exact ⟨s, l, hs, by linarith [S.positive_pause]⟩

/-- Causal agreement before either changed-clock first event is derived
from native schedules. Other-clock records may contain arbitrarily many
events, subject only to their proved finite refractory bound. -/
theorem causal_before_first (F : CoupledFlow H N E) (c : Bool) (p : ℝ) (hp : 0 < p)
    (g : C(E, Fin N → ℝ)) (v : E → Fin N → ℝ)
    (h k : ClockHistories N)
    (hh : ∀ d, (h d).val = nativeActionHistory (F.schedule h d))
    (hk : ∀ d, (k d).val = nativeActionHistory ((alterClock F c p hp g v).schedule k d))
    (b : HorizonTime H)
    (hleft : ∀ j t i, ((F.schedule h c).search j).event = some (t, i) → (b : ℝ) ≤ t)
    (hright : ∀ j t i, (((alterClock F c p hp g v).schedule k c).search j).event =
      some (t, i) → (b : ℝ) ≤ t) :
    ∀ t : HorizonTime H, t ≤ b → F.path h t = F.path k t := by
  let G := alterClock F c p hp g v
  let left (d : Bool) (j : ℕ) := ((F.schedule h d).search j).event
  let right (d : Bool) (j : ℕ) := ((G.schedule k d).search j).event
  let diffs : Set ℝ := {t | t < b ∧ ∃ d j, left d j ≠ right d j ∧
    ∃ i, left d j = some (t, i) ∨ right d j = some (t, i)}
  have hfin : diffs.Finite := by
    have hf (d : Bool) := (native_event_times_finite (F.schedule h d)).union
      (native_event_times_finite (G.schedule k d))
    apply ((hf false).union (hf true)).subset
    rintro t ⟨_, d, j, _, i, he⟩
    cases d
    · left; exact he.imp (fun he ↦ ⟨j, i, he⟩) (fun he ↦ ⟨j, i, he⟩)
    · right; exact he.imp (fun he ↦ ⟨j, i, he⟩) (fun he ↦ ⟨j, i, he⟩)
  have hnone : ¬diffs.Nonempty := by
    intro hne
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image diffs id hfin hne
    have hab : a < b := ha.1
    have hbound : a ∈ Icc 0 H := by
      obtain ⟨_, d, j, _, i, he | he⟩ := ha
      · exact ⟨(mul_nonneg (Nat.cast_nonneg j) (F.pause_pos d).le).trans
          (native_event_time_lower (F.schedule h d) j a i he),
          ((F.schedule h d).search j).attained a i he |>.2.1⟩
      · exact ⟨(mul_nonneg (Nat.cast_nonneg j) (G.pause_pos d).le).trans
          (native_event_time_lower (G.schedule k d) j a i he),
          ((G.schedule k d).search j).attained a i he |>.2.1⟩
    have hl : ∀ d j t i, left d j = some (t, i) → t < a → right d j = some (t, i) := by
      intro d j t i he ht
      by_contra hbad
      have hd : left d j ≠ right d j := fun heq ↦ hbad (heq ▸ he)
      exact (not_le_of_gt ht) (hmin t ⟨ht.trans hab, d, j, hd, i, Or.inl he⟩)
    have hr : ∀ d j t i, right d j = some (t, i) → t < a → left d j = some (t, i) := by
      intro d j t i he ht
      by_contra hbad
      have hd : left d j ≠ right d j := fun heq ↦ hbad (heq.symm ▸ he)
      exact (not_le_of_gt ht) (hmin t ⟨ht.trans hab, d, j, hd, i, Or.inr he⟩)
    have hpast : ∀ d, actionPast a (h d).val = actionPast a (k d).val := by
      intro d
      rw [hh d, hk d]
      exact native_history_past_congr _ _ (hl d) (hr d)
    have hpath := F.causal h k ⟨a, hbound⟩ hpast
    obtain ⟨_, d, j, hbad, i, he | he⟩ := ha
    · have hdc : d ≠ c := by intro hd; subst d; exact (not_le_of_gt hab) (hleft j a i he)
      have he' := coupled_schedule_transfer F h k ⟨a, hbound⟩ hpath d j a i he le_rfl
      have heG : right d j = some (a, i) :=
        (alterClock_other F c p hp g v k hdc j).trans he'
      exact hbad (he.trans heG.symm)
    · have hdc : d ≠ c := by intro hd; subst d; exact (not_le_of_gt hab) (hright j a i he)
      have heF : ((F.schedule k d).search j).event = some (a, i) :=
        (alterClock_other F c p hp g v k hdc j).symm.trans he
      have he' := coupled_schedule_transfer F k h ⟨a, hbound⟩
        (fun t ht ↦ (hpath t ht).symm) d j a i heF le_rfl
      exact hbad (he'.trans he.symm)
  have hl : ∀ d j t i, left d j = some (t, i) → t < b → right d j = some (t, i) := by
    intro d j t i he ht
    by_contra hbad
    exact hnone ⟨t, ht, d, j, (fun heq ↦ hbad (heq ▸ he)), i, Or.inl he⟩
  have hr : ∀ d j t i, right d j = some (t, i) → t < b → left d j = some (t, i) := by
    intro d j t i he ht
    by_contra hbad
    exact hnone ⟨t, ht, d, j, (fun heq ↦ hbad (heq.symm ▸ he)), i, Or.inr he⟩
  apply F.causal h k b
  intro d
  rw [hh d, hk d]
  exact native_history_past_congr _ _ (hl d) (hr d)

theorem firstTime_le_event {g v : ℝ → Fin N → ℝ} {p t : ℝ}
    (S : NativeSchedule g v H p) (j : ℕ) (i : Fin N)
    (he : (S.search j).event = some (t, i)) :
    firstTime (initialSearch S) ≤ (t : WithTop ℝ) := by
  obtain ⟨s, l, hs, hst⟩ := initial_event_le S j i he
  simp only [firstTime, initialSearch_event, hs]
  exact WithTop.coe_le_coe.mpr hst

/-- Raising only the qualification requirement cannot advance that clock's
first hit under a common causal prescribed-history response. The histories
are each native; their pre-hit agreement is a conclusion of the proof. -/
theorem critical_first_time_mono (F : CoupledFlow H N E) (c : Bool) (p : ℝ) (hp : 0 < p)
    (g : C(E, Fin N → ℝ)) (v : E → Fin N → ℝ)
    (h k : ClockHistories N)
    (hh : ∀ d, (h d).val = nativeActionHistory (F.schedule h d))
    (hk : ∀ d, (k d).val = nativeActionHistory ((alterClock F c p hp g v).schedule k d))
    (hg : ∀ z i, 0 ≤ g z i → 0 ≤ F.guard c z i) :
    firstTime (initialSearch (F.schedule h c)) ≤
      firstTime (initialSearch ((alterClock F c p hp g v).schedule k c)) := by
  let G := alterClock F c p hp g v
  change firstTime (initialSearch (F.schedule h c)) ≤ firstTime (initialSearch (G.schedule k c))
  cases he : (initialSearch (G.schedule k c)).event with
  | none => simp only [firstTime, he, le_top]
  | some q =>
    have hb : q.1 ∈ Icc 0 H :=
      ⟨(initialSearch (G.schedule k c)).attained q.1 q.2 he |>.1,
        (initialSearch (G.schedule k c)).attained q.1 q.2 he |>.2.1⟩
    simp only [firstTime, he]
    apply le_of_not_gt
    intro hbad
    have hleft : ∀ j t i, ((F.schedule h c).search j).event = some (t, i) → q.1 ≤ t := by
      intro j t i ht
      have hh := firstTime_le_event (F.schedule h c) j i ht
      exact WithTop.coe_le_coe.mp (hbad.le.trans hh)
    have hright : ∀ j t i, ((G.schedule k c).search j).event = some (t, i) → q.1 ≤ t := by
      intro j t i ht
      have hh := firstTime_le_event (G.schedule k c) j i ht
      simpa only [firstTime, he, WithTop.coe_le_coe] using hh
    have hpath := causal_before_first F c p hp g v h k hh hk ⟨q.1, hb⟩ hleft hright
    have hqual := (initialSearch (G.schedule k c)).attained q.1 q.2 he |>.2.2
    have hval (j : ClockHistories N) :
        (F.path j).IccExtend F.horizon_nonneg q.1 = F.path j ⟨q.1, hb⟩ :=
      Set.IccExtend_val F.horizon_nonneg (F.path j) ⟨q.1, hb⟩
    have hgc : G.guard c = g := by
      change (if c = c then g else F.guard c) = g
      split_ifs with hc
      · rfl
      · exact (hc rfl).elim
    change 0 ≤ G.guard c ((F.path k).IccExtend F.horizon_nonneg q.1) q.2 at hqual
    rw [hgc] at hqual
    rw [hval k, ← hpath ⟨q.1, hb⟩ le_rfl] at hqual
    have hold : 0 ≤ F.guard c ((F.path h).IccExtend F.horizon_nonneg q.1) q.2 := by
      rw [hval h]
      exact hg _ _ hqual
    have hneg := (firstTime_after_iff (initialSearch (F.schedule h c)) hb).mp hbad
    exact (not_lt_of_ge hold) (hneg q.1 ⟨hb.1, le_rfl⟩ q.2)

def nativeHistories (F : CoupledFlow H N E) : ClockHistories N :=
  Classical.choose (coupled_assembly_unique F)

theorem nativeHistories_spec (F : CoupledFlow H N E) :
    ∀ c, (nativeHistories F c).val = nativeActionHistory (F.schedule (nativeHistories F) c) :=
  (Classical.choose_spec (coupled_assembly_unique F)).1

def nativeFirstTime (F : CoupledFlow H N E) (c : Bool) : WithTop ℝ :=
  firstTime (initialSearch (F.schedule (nativeHistories F) c))

def nativeFirstEvent (F : CoupledFlow H N E) (c : Bool) : Option (ℝ × Fin N) :=
  (initialSearch (F.schedule (nativeHistories F) c)).event

theorem nativeFirstTime_mono (F : CoupledFlow H N E) (c : Bool)
    (p : ℝ) (hp : 0 < p) (g : C(E, Fin N → ℝ)) (v : E → Fin N → ℝ)
    (hg : ∀ z i, 0 ≤ g z i → 0 ≤ F.guard c z i) :
    nativeFirstTime F c ≤ nativeFirstTime (alterClock F c p hp g v) c :=
  critical_first_time_mono F c p hp g v _ _ (nativeHistories_spec F)
    (nativeHistories_spec _) hg

theorem alterClock_restore (F : CoupledFlow H N E) (c : Bool)
    (p : ℝ) (hp : 0 < p) (g : C(E, Fin N → ℝ)) (v : E → Fin N → ℝ) :
    alterClock (alterClock F c p hp g v) c (F.pause c) (F.pause_pos c)
      (F.guard c) (F.score c) = F := by
  cases F
  unfold alterClock
  congr 1 <;> funext d <;> cases d <;> cases c <;> simp

theorem nativeFirstTime_pause (F : CoupledFlow H N E) (c : Bool) (p : ℝ) (hp : 0 < p) :
    nativeFirstTime (alterClock F c p hp (F.guard c) (F.score c)) c =
      nativeFirstTime F c := by
  let G := alterClock F c p hp (F.guard c) (F.score c)
  have h₁ := nativeFirstTime_mono F c p hp (F.guard c) (F.score c) (fun _ _ h ↦ h)
  have h₂ := nativeFirstTime_mono G c (F.pause c) (F.pause_pos c) (F.guard c) (F.score c)
    (by
      intro z i hi
      change 0 ≤ (if c = c then F.guard c else F.guard c) z i
      simpa only [ite_self] using hi)
  rw [show alterClock G c (F.pause c) (F.pause_pos c) (F.guard c) (F.score c) = F from
    alterClock_restore F c p hp (F.guard c) (F.score c)] at h₂
  exact le_antisymm h₂ h₁

theorem nativeFirstEvent_pause (F : CoupledFlow H N E) (c : Bool) (p : ℝ) (hp : 0 < p) :
    nativeFirstEvent (alterClock F c p hp (F.guard c) (F.score c)) c =
      nativeFirstEvent F c := by
  let G := alterClock F c p hp (F.guard c) (F.score c)
  let h := nativeHistories F
  let k := nativeHistories G
  have ht := nativeFirstTime_pause F c p hp
  change firstTime (initialSearch (G.schedule k c)) = firstTime (initialSearch (F.schedule h c))
    at ht
  change (initialSearch (G.schedule k c)).event = (initialSearch (F.schedule h c)).event
  cases he : (initialSearch (F.schedule h c)).event with
  | none =>
    cases he' : (initialSearch (G.schedule k c)).event with
    | none => rfl
    | some q => simp only [firstTime, he, he', WithTop.coe_ne_top] at ht
  | some q =>
    have hb : q.1 ∈ Icc 0 H :=
      ⟨(initialSearch (F.schedule h c)).attained q.1 q.2 he |>.1,
        (initialSearch (F.schedule h c)).attained q.1 q.2 he |>.2.1⟩
    have hleft : ∀ j t i, ((F.schedule h c).search j).event = some (t, i) → q.1 ≤ t := by
      intro j t i hi
      have hh := firstTime_le_event (F.schedule h c) j i hi
      simpa only [firstTime, he, WithTop.coe_le_coe] using hh
    have hright : ∀ j t i, ((G.schedule k c).search j).event = some (t, i) → q.1 ≤ t := by
      intro j t i hi
      have hh := firstTime_le_event (G.schedule k c) j i hi
      rw [ht] at hh
      simpa only [firstTime, he, WithTop.coe_le_coe] using hh
    have hpath := causal_before_first F c p hp (F.guard c) (F.score c) h k
      (nativeHistories_spec F) (nativeHistories_spec G) ⟨q.1, hb⟩ hleft hright
    have hext (s : ℝ) (hs : s ∈ Icc 0 q.1) :
        (F.path h).IccExtend F.horizon_nonneg s = (F.path k).IccExtend F.horizon_nonneg s := by
      let t : HorizonTime H := ⟨s, hs.1, hs.2.trans hb.2⟩
      rw [show (F.path h).IccExtend F.horizon_nonneg s = F.path h t from
        Set.IccExtend_val F.horizon_nonneg (F.path h) t,
        show (F.path k).IccExtend F.horizon_nonneg s = F.path k t from
          Set.IccExtend_val F.horizon_nonneg (F.path k) t]
      exact hpath t hs.2
    have hg : G.guard c = F.guard c := by
      change (if c = c then F.guard c else F.guard c) = F.guard c
      exact ite_self _
    have hv : G.score c = F.score c := by
      change (if c = c then F.score c else F.score c) = F.score c
      exact ite_self _
    apply native_event_local_transfer (initialSearch (F.schedule h c))
      (initialSearch (G.schedule k c)) rfl q.2 he hb.2
    · intro s hs
      change F.guard c ((F.path h).IccExtend F.horizon_nonneg s) =
        G.guard c ((F.path k).IccExtend F.horizon_nonneg s)
      rw [hg, hext s hs]
    · change F.score c ((F.path h).IccExtend F.horizon_nonneg q.1) =
        G.score c ((F.path k).IccExtend F.horizon_nonneg q.1)
      rw [hv, hext q.1 ⟨hb.1, le_rfl⟩]

end
end MindFormal.A630TwoRaces
