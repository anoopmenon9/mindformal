import MindFormal.Equations.NativeRecordMeasurability
import MindFormal.Run.NativeHistory
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.12: next release from the real hit-time encoding. The max only
totalizes the operation off valid native records; actual hit times are nonnegative. -/
def nativeReleaseUpdate {H pause : ℝ} (hH : 0 ≤ H) (hp : 0 < pause) (t : ℝ) : ℝ≥0 :=
  ⟨(if t ≤ H then max t 0 else H)+pause, by split <;> positivity⟩

/-- 02.12: the release update is Borel measurable in the encoded hit time,
for a nonnegative horizon and positive pause. This includes the deferral branch
and does not assume a measurable event or recursively defined release. -/
theorem nativeReleaseUpdate_measurable {H pause : ℝ} (hH : 0 ≤ H) (hp : 0 < pause) :
    Measurable (nativeReleaseUpdate hH hp) := by
  apply Measurable.subtype_mk
  exact ((measurable_id.max measurable_const).ite
    (measurableSet_le measurable_id measurable_const) measurable_const).add measurable_const

/-- 02.12: releases recursively generated from the actual first-hit kernel
on one supplied continuous guard path. The same fixed ranking scores are used. -/
def nativeReleaseRec {H pause : ℝ} {N : ℕ} (hH : 0 ≤ H) (hp : 0 < pause)
    (guard : C(HorizonTime H, Fin N → ℝ)) (score : ℝ → Fin N → ℝ) : ℕ → ℝ≥0
  | 0 => 0
  | n+1 => nativeReleaseUpdate hH hp (nativeHitTime
      (compactNativeSearch hH (nativeReleaseRec hH hp guard score n, guard) score))

/-- 02.12: an explicit native schedule whose release recursion admits the
measurability proof below. Its fields are derived from first-hit search. -/
def measurableNativeSchedule {H pause : ℝ} {N : ℕ} (hH : 0 ≤ H) (hp : 0 < pause)
    (guard : C(HorizonTime H, Fin N → ℝ)) (score : ℝ → Fin N → ℝ) :
    NativeSchedule (fun t i ↦ guard.IccExtend hH t i) score H pause where
  positive_pause := hp
  release := fun n ↦ nativeReleaseRec hH hp guard score n
  initial_release := rfl
  search := fun n ↦ compactNativeSearch hH (nativeReleaseRec hH hp guard score n, guard) score
  next_release := by
    intro n t i he
    have ht := (compactNativeSearch hH (nativeReleaseRec hH hp guard score n, guard) score).attained
      t i he
    have ht0 : 0 ≤ t := (nativeReleaseRec hH hp guard score n).property.trans ht.1
    change (nativeReleaseUpdate hH hp (nativeHitTime
      (compactNativeSearch hH (nativeReleaseRec hH hp guard score n, guard) score)) : ℝ) = t+pause
    change (if nativeHitTime (compactNativeSearch hH
      (nativeReleaseRec hH hp guard score n, guard) score) ≤ H then
      max (nativeHitTime (compactNativeSearch hH
        (nativeReleaseRec hH hp guard score n, guard) score)) 0 else H)+pause = t+pause
    simp [nativeHitTime, he, ht.2.1, max_eq_left ht0]
  terminal := by
    intro n he
    have hr : (nativeReleaseRec hH hp guard score (n+1) : ℝ) = H+pause := by
      change (nativeReleaseUpdate hH hp (nativeHitTime
        (compactNativeSearch hH (nativeReleaseRec hH hp guard score n, guard) score)) : ℝ) = H+pause
      change (if nativeHitTime (compactNativeSearch hH
        (nativeReleaseRec hH hp guard score n, guard) score) ≤ H then
        max (nativeHitTime (compactNativeSearch hH
          (nativeReleaseRec hH hp guard score n, guard) score)) 0 else H)+pause = H+pause
      simp [nativeHitTime, he]
    cases hn : (compactNativeSearch hH
        (nativeReleaseRec hH hp guard score (n+1), guard) score).event with
    | none => rfl
    | some p =>
      have ht := (compactNativeSearch hH
        (nativeReleaseRec hH hp guard score (n+1), guard) score).attained
        p.1 p.2 hn
      rw [hr] at ht
      linarith [ht.1, ht.2.1]

/-- 02.12, B3: every recursively generated release is measurable in arbitrary
parameters when the compact guard path is measurable and ranking scores are
jointly measurable in parameter and time. H>=0 and positive pause are fixed.
Induction composes the proved first-hit/priority kernel and release update. -/
theorem nativeReleaseRec_measurable {Ω : Type*} [MeasurableSpace Ω]
    {H pause : ℝ} {N : ℕ} (hH : 0 ≤ H) (hp : 0 < pause)
    (guard : Ω → C(HorizonTime H, Fin N → ℝ)) (score : Ω → ℝ → Fin N → ℝ)
    (hg : Measurable guard) (hs : Measurable (fun p : Ω × ℝ ↦ score p.1 p.2)) :
    ∀ n, Measurable (fun z ↦ nativeReleaseRec hH hp (guard z) (score z) n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hr := compactNativeRecord_measurable_parameters hH
      (fun z ↦ nativeReleaseRec hH hp (guard z) (score z) n) guard score ih hg hs
    exact (nativeReleaseUpdate_measurable hH hp).comp hr.fst

/-- 02.12, B3: for H>=0, finite labels and a fixed positive pause, every slot
of the complete native timed record is measurable on any measurable parameter
space, in a supplied measurable compact guard path and jointly measurable ranking
scores. The optional event is encoded by actual time/label or (H+1, last).
The theorem constructs the whole recursive schedule; measurability of the
coupled state supplying its guard path remains a separate obligation. -/
theorem nativeScheduleRecord_measurable {Ω : Type*} [MeasurableSpace Ω]
    {H pause : ℝ} {N : ℕ} (hH : 0 ≤ H) (hp : 0 < pause)
    (guard : Ω → C(HorizonTime H, Fin N → ℝ)) (score : Ω → ℝ → Fin N → ℝ)
    (hg : Measurable guard) (hs : Measurable (fun p : Ω × ℝ ↦ score p.1 p.2)) (n : ℕ) :
    Measurable (fun z ↦ ((measurableNativeSchedule hH hp (guard z) (score z)).search n).event.elim
      (H+1, Fin.last N) (fun q ↦ (q.1, q.2.castSucc))) := by
  have hr := compactNativeRecord_measurable_parameters hH
    (fun z ↦ nativeReleaseRec hH hp (guard z) (score z) n) guard score
    (nativeReleaseRec_measurable hH hp guard score hg hs n) hg hs
  convert hr using 1
  funext z
  exact (compactNativeRecord_exact hH
    (nativeReleaseRec hH hp (guard z) (score z) n, guard z) (score z)).symm

/-- 02.12: decode the finite-label event encoding into a typed history slot;
the last label is the empty marker and erases the unused time coordinate. -/
def nativeRecordHistorySlot {N : ℕ} (p : ℝ × Fin (N + 1)) : ActionSlot (Fin N) :=
  if p.2 = Fin.last N then emptyActionSlot (Fin N)
  else (p.1, Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl i) p.2)

/-- 02.12, B3: decoding real event times and finite labels into timed action
slots is measurable for every finite label count, including zero. Empty labels
map to the canonical empty slot; no random-event or stopping-time premise is used. -/
theorem nativeRecordHistorySlot_measurable {N : ℕ} :
    Measurable (nativeRecordHistorySlot (N := N)) := by
  exact measurable_const.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (measurable_fst.prodMk ((measurable_of_finite _).comp measurable_snd))

/-- 02.12, B3: the entire finite typed history extracted from the constructed
native schedule is measurable in arbitrary parameters. Assumptions are H>=0,
positive pause, a measurable continuous guard path and jointly measurable
ranking scores. The subtype has the product/subtype sigma algebra; finite
support and chronological validity are already derived from native recursion.
This does not assume or prove measurable dependence of a coupled physical state. -/
theorem nativeActionHistory_measurable {Ω : Type*} [MeasurableSpace Ω]
    {H pause : ℝ} {N : ℕ} (hH : 0 ≤ H) (hp : 0 < pause)
    (guard : Ω → C(HorizonTime H, Fin N → ℝ)) (score : Ω → ℝ → Fin N → ℝ)
    (hg : Measurable guard) (hs : Measurable (fun p : Ω × ℝ ↦ score p.1 p.2)) :
    Measurable (fun z ↦ nativeActionHistory
      (measurableNativeSchedule hH hp (guard z) (score z))) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro n
  have hm := nativeRecordHistorySlot_measurable.comp
    (nativeScheduleRecord_measurable hH hp guard score hg hs n)
  convert hm using 1
  funext z
  cases he : ((measurableNativeSchedule hH hp (guard z) (score z)).search n).event with
  | none => simp [he, nativeRecordHistorySlot]
  | some p => simp [he, nativeRecordHistorySlot]

end
end MindFormal
