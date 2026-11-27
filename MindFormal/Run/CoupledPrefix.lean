import MindFormal.Run.NativeAdvance
import MindFormal.Equations.NativeMeasurability
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- 02.12: valid finite histories for the two clocks; false is action and
true is focus. The world reads only the action history. -/
abbrev ClockHistories (N : ℕ) :=
  Bool → {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}

/-- 02.12: the response to prescribed finite records, before native coupling.
The physical constructor below supplies this from the original equations.
Strict-past agreement implies agreement of continuous states through the read
time; this is a causal fixed-input property, not coupled existence. -/
structure CoupledFlow (H : ℝ) (N : ℕ) (E : Type*) [TopologicalSpace E] where
  horizon_nonneg : 0 ≤ H
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  guard : Bool → C(E, Fin N → ℝ)
  score : Bool → E → Fin N → ℝ
  path : ClockHistories N → C(HorizonTime H, E)
  causal : ∀ h k (a : HorizonTime H),
    (∀ c, actionPast a (h c).val = actionPast a (k c).val) →
    ∀ t : HorizonTime H, t ≤ a → path h t = path k t

/-- 02.12: native schedules observed on the given-record response path. -/
def CoupledFlow.schedule {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N) (c : Bool) :=
  nativeScheduleOfPaths (fun t ↦ F.guard c ((F.path h).IccExtend F.horizon_nonneg t))
    (fun t ↦ F.score c ((F.path h).IccExtend F.horizon_nonneg t)) H (F.pause c)
    (F.pause_pos c) (fun _ ↦ by fun_prop)

/-- 02.12: accepted record prefixes of one physical response, with a common
cursor. The first unaccepted hit is no earlier than the cursor. After the
initial resolution and every subsequent step it is strictly later. -/
structure CoupledPrefix {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) where
  history : ClockHistories N
  count : Bool → ℕ
  time : HorizonTime H
  records_eq : ∀ c, (history c).val = nativePrefixHistory (F.schedule history c) (count c)
  occupied : ∀ c k, k < count c → ∃ p, ((F.schedule history c).search k).event = some p
  accepted_le : ∀ c k, k < count c → ∀ t i,
    ((F.schedule history c).search k).event = some (t, i) → t ≤ time
  next_ge : ∀ c t i, ((F.schedule history c).search (count c)).event = some (t, i) →
    (time : ℝ) ≤ t

/-- 02.12: the two next refractory releases, derived from accepted records. -/
def CoupledPrefix.release {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) : ℝ :=
  (F.schedule P.history c).release (P.count c)

/-- 02.12: a pending future release; releases already resolved at the cursor
are omitted. Focus expiry equals its refractory release because its duration
is the same positive rho. H+1 denotes absence from the horizon. -/
def CoupledPrefix.pending {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) : ℝ :=
  if (P.time : ℝ) < P.release c then P.release c else H+1

/-- 02.12: least of the horizon, two first hits, and two pending releases.
The focus release includes its pulse expiry. Both hits at a tie will be accepted. -/
def CoupledPrefix.nextValue {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) : ℝ :=
  min H (min
    (min (nativeHitTime ((F.schedule P.history false).search (P.count false)))
      (nativeHitTime ((F.schedule P.history true).search (P.count true))))
    (min (P.pending false) (P.pending true)))

/-- 02.12: all five candidates for the merged next switch are at or beyond
the current cursor, and the chosen time is within the horizon. The prefix
supplies native search rules and past acceptance; no positive elapsed time
is assumed at initialization, when qualified guards may fire at zero. -/
theorem coupled_next_bounds {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) :
    (P.time : ℝ) ≤ P.nextValue ∧ P.nextValue ≤ H := by
  have hh (c : Bool) : (P.time : ℝ) ≤
      nativeHitTime ((F.schedule P.history c).search (P.count c)) := by
    cases he : ((F.schedule P.history c).search (P.count c)).event with
    | none => simp only [nativeHitTime, he, Option.elim_none]; linarith [P.time.property.2]
    | some p => simpa [nativeHitTime, he] using P.next_ge c p.1 p.2 he
  have hr (c : Bool) : (P.time : ℝ) ≤ P.pending c := by
    unfold CoupledPrefix.pending
    split_ifs with h
    · exact h.le
    · linarith [P.time.property.2]
  exact ⟨le_min P.time.property.2 (le_min (le_min (hh false) (hh true))
    (le_min (hr false) (hr true))), min_le_left _ _⟩

/-- 02.12: the selected merged switch lies in the compact horizon. -/
def CoupledPrefix.nextTime {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) : HorizonTime H :=
  ⟨P.nextValue, P.time.property.1.trans (coupled_next_bounds P).1,
    (coupled_next_bounds P).2⟩

/-- 02.12: the merged switch precedes either clock's next hit. Supplied
prefix invariants alone suffice; the minimum also includes both releases and
the horizon, so a clock need not fire at that switch. This is deterministic. -/
theorem coupled_next_le_hit {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) :
    P.nextValue ≤ nativeHitTime ((F.schedule P.history c).search (P.count c)) := by
  cases c
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))

/-- 02.12: agreement of two response paths through a transfers any native
event through a, with the same clock and positive pause. Finite labels, a in
the common horizon and continuous qualification observations are built into
CoupledFlow. Ranking observations are arbitrary; equality at the hit suffices. -/
theorem coupled_schedule_transfer {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h k : ClockHistories N) (a : HorizonTime H)
    (he : ∀ t : HorizonTime H, t ≤ a → F.path h t = F.path k t) (c : Bool) :
    ∀ n t i, ((F.schedule h c).search n).event = some (t, i) → t ≤ a →
      ((F.schedule k c).search n).event = some (t, i) := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) :
      (F.path h).IccExtend F.horizon_nonneg t = (F.path k).IccExtend F.horizon_nonneg t := by
    let u : HorizonTime H := ⟨t, ht.1, ht.2.trans a.property.2⟩
    rw [show (F.path h).IccExtend F.horizon_nonneg t = F.path h u from
      Set.IccExtend_val F.horizon_nonneg (F.path h) u]
    rw [show (F.path k).IccExtend F.horizon_nonneg t = F.path k u from
      Set.IccExtend_val F.horizon_nonneg (F.path k) u]
    exact he u ht.2
  exact native_schedule_local_transfer (F.schedule h c) (F.schedule k c) a.property.2
    (fun t ht ↦ congrArg (F.guard c) (hp t ht))
    (fun t ht ↦ congrArg (F.score c) (hp t ht))

end
end MindFormal
