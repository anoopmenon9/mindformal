/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.CutHistory

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A1067NativeFlowKernel A1017BlankCoding RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {N n p q m M : ℕ} {H : ℝ≥0}
  {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q) (x : Ω → LiveStart H N n p q) (mark : Fin N → Fin M)
  {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))

/-- The potential live state is computed on the actual samples from cut
information. The stopped state uses this branch only before absorption. -/
def liveAtCut (τ : Ω → ℝ≥0) (ω : Ω) : LiveStart H N n p q :=
  advanceLive (x ω) (τ ω) (E.observed.path () (τ ω) ω)
    (E.observed.records (τ ω) ω () true).val

theorem liveAtCut_known (hx : Measurable[F 0] x) :
    Measurable[hτ.measurableSpace] (liveAtCut E x τ) := by
  have hxle := (isStoppingTime_const F (0 : ℝ≥0)).measurableSpace_mono hτ
    (fun ω ↦ WithTop.coe_le_coe.mpr (show 0 ≤ τ ω from zero_le))
  rw [IsStoppingTime.measurableSpace_const] at hxle
  have hp := (cut_adapted (E.observed.adapted ()) (E.observed.continuous ()) hτ 0).measurable
  rw [cutFiltration_zero] at hp
  have hrec := cut_records_measurable E.observed hτ
  let : MeasurableSpace Ω := hτ.measurableSpace
  have ht : Measurable τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  exact measurable_advanceLive (hx.mono hxle le_rfl) ht (by simpa only [add_zero] using hp)
    ((measurable_clockAt true).comp hrec)

theorem liveAtCut_actual (ω : Ω) (ht : τ ω < actualDuration E x ω) :
    actualState E x mark (τ ω) ω = .inl (liveAtCut E x τ ω) := by
  have hc := (E.observed.records H ω () false).property
  have he := (actual_firstSlot E x ω (τ ω)).trans (firstSlot_before hc ht)
  have hd : τ ω < remaining (x ω) := ht.trans_le (phaseHit_le _)
  rw [actualState, stateAt, he]
  exact ite_eq_left ⟨hd, rfl⟩

theorem remaining_liveAtCut (ω : Ω) (ht : τ ω ≤ remaining (x ω)) :
    remaining (liveAtCut E x τ ω) = remaining (x ω) - τ ω := by
  have hcal : (x ω).1.val.1 + τ ω ≤ H :=
    add_le_of_le_tsub_left_of_le (x ω).1.property ht
  simp only [remaining, liveAtCut, advanceLive, min_eq_right hcal, tsub_add_eq_tsub_tsub]

theorem cut_slot (ω : Ω) :
    firstSlot (remaining (x ω)) (E.observed.records (τ ω + H) ω () false).val =
      firstSlot (remaining (x ω)) (E.observed.records H ω () false).val := by
  rw [E.observed.records_prefix (show H ≤ τ ω + H from le_add_self)]
  exact (firstSlot_limit (remaining_le (x ω)) _).symm

theorem cutV_unset (ω : Ω) (ht : τ ω < actualDuration E x ω)
    (hr : E.observed.release () ω false = 0) : cutRelease E.observed τ () ω false = 0 := by
  have he := cut_slot (τ := τ) E x ω
  have h : τ ω < phaseHit (remaining (x ω))
      (firstSlot (remaining (x ω)) (E.observed.records (τ ω + H) ω () false).val) := by
    rwa [he]
  have h₀ := strictV_empty (E.observed.records (τ ω + H) ω () false).property h
  unfold cutRelease
  rw [strict_records_horizon E.observed (τ ω) H ω () false]
  simp [remainingRelease, release, hr, h₀,
    Real.toNNReal_eq_zero.mpr (neg_nonpos.mpr (τ ω).coe_nonneg)]

variable [F.IsRightContinuous] (K : ℝ≥0) (hK : ∀ ω, τ ω ≤ K)
  (inp : Fin N) (hx : Measurable[F 0] x)
  (hin : ∀ t ω, E.observed.input t ω () =
    choiceInput inp (E.observed.member ()).sensed (x ω).2)

abbrev cutExperiment :=
  cutConstantExperiment hτ E K hK inp (fun ω ↦ (x ω).2) hx.snd hin

include hτ in
omit [F.IsRightContinuous] in
private theorem cut_history_at (s : ℝ≥0) (ω : Ω) (c : Bool) :
    ((cutExperiment E x hτ K hK inp hx hin).observed.records s ω () c).val =
      onsetHistory (τ ω) (E.observed.records (τ ω + s) ω () c).val :=
  cut_native_records E.observed hτ s ω () c

omit [F.IsRightContinuous] in
private theorem liveAtCut_calendar (ω : Ω) (ht : τ ω ≤ remaining (x ω)) :
    (liveAtCut E x τ ω).1.val.1 = (x ω).1.val.1 + τ ω := by
  exact min_eq_right (add_le_of_le_tsub_left_of_le (x ω).1.property ht)

include hτ in
omit [F.IsRightContinuous] in
theorem cut_duration_record (ω : Ω) (ht : τ ω < actualDuration E x ω) :
    let C := cutExperiment E x hτ K hK inp hx hin
    let y := liveAtCut E x τ
    actualDuration C y ω = actualDuration E x ω - τ ω ∧
      actualRecord C y mark ω = actualRecord E x mark ω := by
  let C := cutExperiment E x hτ K hK inp hx hin
  let y := liveAtCut E x τ
  let d := remaining (x ω)
  let h := (E.observed.records (τ ω + H) ω () false).val
  have hh : ChronologicalHistory h := (E.observed.records (τ ω + H) ω () false).property
  have htd : τ ω ≤ d := ht.le.trans (phaseHit_le _)
  have hfirst : firstSlot d h = firstSlot d (E.observed.records H ω () false).val :=
    cut_slot E x ω
  have hhit : τ ω < phaseHit d (firstSlot d h) := by rwa [hfirst]
  have hhist : (actualView (H := H) C ω).2 false = onsetHistory (τ ω) h :=
    cut_history_at E x hτ K hK inp hx hin H ω false
  have hrem : remaining (y ω) = d - τ ω := remaining_liveAtCut E x ω htd
  constructor
  · change phaseHit (remaining (y ω)) (firstSlot (remaining (y ω)) ((actualView C ω).2 false))
      = phaseHit d (firstSlot d (E.observed.records H ω () false).val) - τ ω
    rw [hrem, hhist, firstDuration_onset hh hhit, hfirst]
  · change groupChoice mark H (shiftActionSlot ((y ω).1.val.1 : ℝ)
      (firstSlot (remaining (y ω)) ((actualView C ω).2 false))) =
      groupChoice mark H (shiftActionSlot ((x ω).1.val.1 : ℝ)
        (firstSlot d (E.observed.records H ω () false).val))
    rw [hrem, hhist, firstSlot_onset hh hhit, hfirst, shiftActionSlot_add,
      liveAtCut_calendar E x ω htd, NNReal.coe_add, add_neg_cancel_right]

include hτ in
omit [F.IsRightContinuous] in
private theorem liveAtCut_compose (ω : Ω) (s : ℝ≥0)
    (ht : τ ω ≤ remaining (x ω)) :
    let C := cutExperiment E x hτ K hK inp hx hin
    liveAtCut C (liveAtCut E x τ) (fun _ ↦ s) ω =
      liveAtCut E x (fun ω ↦ τ ω + s) ω := by
  let D := (E.observed.records (τ ω + s) ω () true).val
  let P := actionPast (τ ω) D
  let Q := actionPast s (onsetHistory (τ ω) D)
  have hd : ChronologicalHistory D := (E.observed.records (τ ω + s) ω () true).property
  have hj : joinHistory (τ ω) P Q = actionPast ((τ ω + s : ℝ≥0) : ℝ) D := by
    conv_rhs => rw [← joinHistory_strict_onset hd (τ ω), NNReal.coe_add,
      ← joinHistory_past,
      actionPast_join_window _ _ s.coe_nonneg _ _ (strict_before_or_empty _ _)]
  have hbefore (j : ℕ) (i : Fin N) (hi : (P.val j).2 = .inl i) :
      (P.val j).1 ≤ (τ ω : ℝ) :=
    ((strict_onset_valid hd (τ ω)).2.1 j i hi).le
  have hp : actionPast (τ ω) (E.observed.records (τ ω) ω () true).val = P :=
    strict_records_horizon E.observed (τ ω) s ω () true
  have hcut := cut_history_at E x hτ K hK inp hx hin s ω true
  have hcomp := advanceMemory_compose (x ω).1.val.2.2 (τ ω) s P Q hbefore
  rw [hj] at hcomp
  apply Prod.ext
  · apply Subtype.ext
    change (min H ((liveAtCut E x τ ω).1.val.1 + s),
      physicalRetract (E.observed.path () (τ ω + s) ω),
      advanceMemory (advanceMemory (x ω).1.val.2.2 (τ ω)
        (actionPast (τ ω) (E.observed.records (τ ω) ω () true).val)) s
          (actionPast s
            ((cutExperiment E x hτ K hK inp hx hin).observed.records s ω () true).val)) =
      (min H ((x ω).1.val.1 + (τ ω + s)),
        physicalRetract (E.observed.path () (τ ω + s) ω),
        advanceMemory (x ω).1.val.2.2 (τ ω + s) (actionPast ((τ ω + s : ℝ≥0) : ℝ) D))
    rw [liveAtCut_calendar E x ω ht, add_assoc, hp, hcut]
    exact Prod.ext rfl (Prod.ext rfl hcomp)
  · rfl

include hτ in
omit [F.IsRightContinuous] in
/-- After a living cut, the reified experiment has exactly the residual
stopped path and original calendar record. -/
theorem cut_state (ω : Ω) (s : ℝ≥0) (ht : τ ω < actualDuration E x ω) :
    actualState (cutExperiment E x hτ K hK inp hx hin) (liveAtCut E x τ) mark s ω =
      actualState E x mark (τ ω + s) ω := by
  let C := cutExperiment E x hτ K hK inp hx hin
  let y := liveAtCut E x τ
  obtain ⟨hd, hr⟩ := cut_duration_record E x mark hτ K hK inp hx hin ω ht
  change actualDuration C y ω = _ at hd
  change actualRecord C y mark ω = _ at hr
  by_cases hs : τ ω + s < actualDuration E x ω
  · have hsd : s < actualDuration C y ω := by
      rw [hd, lt_tsub_iff_left]
      exact hs
    change actualState C y mark s ω = _
    rw [liveAtCut_actual (τ := fun _ ↦ s) C y mark ω hsd,
      liveAtCut_actual (τ := fun ω ↦ τ ω + s) E x mark ω hs]
    exact congrArg Sum.inl
      (liveAtCut_compose E x hτ K hK inp hx hin ω s (ht.le.trans (phaseHit_le _)))
  · have hsd : ¬ s < actualDuration C y ω := by
      rw [hd, lt_tsub_iff_left]
      exact hs
    rw [actualState_view C, actualState_view E, viewState, viewState]
    change (if s < actualDuration C y ω then _ else
      (Sum.inr (actualRecord C y mark ω) : NativeState H N n p q M)) =
      (if τ ω + s < actualDuration E x ω then _ else
        (Sum.inr (actualRecord E x mark ω) : NativeState H N n p q M))
    rw [ite_eq_right hsd, ite_eq_right hs, hr]

end
end MindFormal.A1553NativeStopping
