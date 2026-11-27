/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.StoppedRead
import MindFormal.Run.A1553NativeStopping.CutExperiment

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A1067NativeFlowKernel
  A1017BlankCoding
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {N n p q m M : ℕ} {H : ℝ≥0}

theorem firstSlot_full_time {d : ℝ≥0} {h : FiniteActionHistory (Fin N)} {j : Fin N}
    (hj : (firstSlot d h).2 = .inl j) :
    firstSlot d h = h.val 0 ∧ (firstSlot d h).1.toNNReal ≤ d := by
  have he := censorHistory_val (d : WithTop ℝ≥0) h 0
  change firstSlot d h = _ at he
  by_cases h0 : slotTime (h.val 0) ≤ (d : WithTop ℝ≥0)
  · rw [ite_eq_left h0] at he
    exact ⟨he, he.symm ▸ WithTop.coe_le_coe.mp h0⟩
  · rw [he, ite_eq_right h0] at hj
    exact (Sum.inr_ne_inl hj).elim

theorem firstSlot_before {d t : ℝ≥0} {h : FiniteActionHistory (Fin N)}
    (hh : ChronologicalHistory h) (ht : t < phaseHit d (firstSlot d h)) :
    firstSlot t (censorHistory d h) = emptyActionSlot (Fin N) := by
  let s := firstSlot d h
  have hch := censorHistory_chronological (d : WithTop ℝ≥0) hh
  rw [firstSlot, censorHistory_val]
  change (if slotTime s ≤ (t : WithTop ℝ≥0) then s else _) = _
  rcases hs : s.2 with j | u
  · have hd : s.1.toNNReal ≤ d := (firstSlot_full_time hs).2
    rw [phaseHit, hs, min_eq_right hd] at ht
    exact ite_eq_right (fun he ↦ ht.not_ge (WithTop.coe_le_coe.mp he))
  · have he := hch.2.2.2 0 (by cases u; exact hs)
    change s = _ at he
    rw [he]
    split_ifs <;> rfl

/-- Reads available at the cut suffice to decide whether the state is living,
including at a V event or at the terminal calendar time. -/
def stateAt (mark : Fin N → Fin M) (x : LiveStart H N n p q) (t : ℝ≥0)
    (s : St N n p q) (h : Bool → FiniteActionHistory (Fin N)) : NativeState H N n p q M :=
  let a := firstSlot (remaining x) (h false)
  if t < remaining x ∧ a.2 = .inr () then .inl (advanceLive x t s (h true))
  else .inr (groupChoice mark H (shiftActionSlot (x.1.val.1 : ℝ) a))

theorem measurable_stateAt (mark : Fin N → Fin M) {U : Type*} [MeasurableSpace U]
    {x : U → LiveStart H N n p q} {s : U → St N n p q} {t : U → ℝ≥0}
    {h : U → Bool → FiniteActionHistory (Fin N)}
    (hx : Measurable x) (ht : Measurable t) (hs : Measurable s) (hh : Measurable h) :
    Measurable (fun u ↦ stateAt mark (x u) (t u) (s u) (h u)) := by
  have ha := measurable_firstSlot (measurable_remaining.comp hx)
    ((measurable_pi_apply false).comp hh)
  exact (measurable_inl.comp (measurable_advanceLive hx ht hs
      ((measurable_pi_apply true).comp hh))).ite
    ((measurableSet_lt ht (measurable_remaining.comp hx)).inter
      (ha.snd (measurableSet_singleton (Sum.inr ()))))
    (measurable_inr.comp ((measurable_groupChoice mark H).comp
      (shiftActionSlot_measurable.comp ((measurable_coe_nnreal_real.comp
        (measurable_fst.comp (measurable_subtype_coe.comp hx.fst))).prodMk ha))))

theorem measurable_clockAt (c : Bool) :
    Measurable (fun h : GroupClockHistories Unit (fun _ ↦ N) ↦ (h () c).val) :=
  measurable_subtype_coe.comp ((measurable_pi_apply c).comp (measurable_pi_apply ()))

section Actual
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q) (x : Ω → LiveStart H N n p q) (mark : Fin N → Fin M)

/-- Full closed histories and the continuous physical path of the actual run. -/
def actualView (ω : Ω) : NativeView H N n p q :=
  (pathOn H (E.observed.path ()) (E.observed.continuous ()) ω,
    fun c ↦ (E.observed.records H ω () c).val)

theorem actualView_path (ω : Ω) {t : ℝ≥0} (ht : t ≤ H) :
    (actualView E (H := H) ω).1 (phaseTime H t) = E.observed.path () t ω := by
  change E.observed.path () ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal ω = _
  rw [phaseTime_toNNReal ht]

theorem actualView_measurable : Measurable (actualView (H := H) E) := by
  have h : Measurable[F H] (actualView (H := H) E) := by
    have hp := measurable_processPath (E.observed.adapted ()) (E.observed.continuous ()) H
    have hr := E.observed.measurable_records H
    let : MeasurableSpace Ω := F H
    exact hp.prodMk (Measurable.of_eval (fun c ↦ (measurable_clockAt c).comp hr))
  exact h.mono (F.le H) le_rfl

def actualState (t : ℝ≥0) (ω : Ω) : NativeState H N n p q M :=
  stateAt mark (x ω) t (E.observed.path () t ω)
    (fun c ↦ (E.observed.records t ω () c).val)

def actualDuration (ω : Ω) : ℝ≥0 := viewDuration (x ω) (actualView E ω)

def actualRecord (ω : Ω) : ChoiceRecord M H := viewRecord mark (x ω) (actualView E ω)

theorem actual_firstSlot (ω : Ω) (t : ℝ≥0) :
    firstSlot (remaining (x ω)) (E.observed.records t ω () false).val =
      firstSlot t (censorHistory (remaining (x ω)) (E.observed.records H ω () false).val) := by
  by_cases ht : t ≤ H
  · rw [E.observed.records_prefix ht]
    exact firstSlot_censor _ _ _
  · have hH : H ≤ t := le_of_not_ge ht
    have hd : remaining (x ω) ≤ H := remaining_le _
    rw [← firstSlot_censor, E.observed.records_prefix hH]
    change firstSlot (remaining (x ω)) (E.observed.records t ω () false).val =
      firstSlot (remaining (x ω))
        (censorHistory t (censorHistory H (E.observed.records t ω () false).val))
    simp only [firstSlot, censorHistory_censorHistory, min_eq_right (WithTop.coe_le_coe.mpr hH),
      min_eq_left (WithTop.coe_le_coe.mpr hd)]

theorem actualState_view (ω : Ω) (t : ℝ≥0) :
    actualState E x mark t ω = viewState mark (x ω) (actualView E ω) t := by
  let d := remaining (x ω)
  let h := (E.observed.records H ω () false).val
  let v := actualView (H := H) E ω
  have hc : ChronologicalHistory h := (E.observed.records H ω () false).property
  have ha := actual_firstSlot E x ω t
  change firstSlot d (E.observed.records t ω () false).val =
    firstSlot t (censorHistory d h) at ha
  by_cases ht : t < viewDuration (x ω) v
  · have hd : t < d := ht.trans_le (phaseHit_le _)
    have hh : t ≤ H := hd.le.trans (remaining_le _)
    have hnone := firstSlot_before hc ht
    rw [actualState, stateAt, ha, hnone, viewState, ite_eq_left ht]
    rw [ite_eq_left ⟨hd, rfl⟩, actualView_path E ω hh]
    change Sum.inl (advanceLive (x ω) t _ _) = Sum.inl (advanceLive (x ω) t _ _)
    have hstrict : actionPast (t : ℝ) (E.observed.records t ω () true).val =
        actionPast (t : ℝ) (E.observed.records H ω () true).val := by
      rw [E.observed.records_prefix hh]
      exact actionPast_censorHistory (E.observed.records H ω () true).property le_rfl
    unfold advanceLive
    rw [hstrict]
    rfl
  · have hknown := firstSlot_known hc (le_of_not_gt ht)
    rw [actualState, stateAt, ha, hknown, viewState, ite_eq_right ht, viewRecord]
    refine ite_eq_right fun he ↦ ht ?_
    change t < phaseHit d (firstSlot d h)
    rw [phaseHit, he.2]
    exact he.1

variable (hx : Measurable[F 0] x)

include hx in
theorem actualState_atCut {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω ↦ actualState E x mark (τ ω) ω) := by
  have hxle := (isStoppingTime_const F (0 : ℝ≥0)).measurableSpace_mono hτ
    (fun ω ↦ WithTop.coe_le_coe.mpr (show 0 ≤ τ ω from zero_le))
  rw [IsStoppingTime.measurableSpace_const] at hxle
  have hp := (cut_adapted (E.observed.adapted ()) (E.observed.continuous ()) hτ 0).measurable
  rw [cutFiltration_zero] at hp
  have hr := cut_records_measurable E.observed hτ
  let : MeasurableSpace Ω := hτ.measurableSpace
  have ht : Measurable τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  exact measurable_stateAt mark (hx.mono hxle le_rfl) ht
    (by simpa only [add_zero] using hp)
    (Measurable.of_eval (fun c ↦ (measurable_clockAt c).comp hr))

variable [F.IsRightContinuous] {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  (hI : HSInstanceAdmission I) (inp : Fin N) (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (hin : ∀ t ω, E.observed.input t ω () =
    A1017BlankCoding.choiceInput inp I.sensed (x ω).2)
  (hstart : ∀ᵐ ω ∂μ, E.observed.path () 0 ω = (x ω).1.val.2.1)
  (hrel : ∀ ω, E.observed.release () ω true = focusDebt (I.pause true) (x ω).1.val.2.2)
  (hpulse : ∀ ω, E.observed.pulseRemaining () ω = focusPulse (I.pause true) (x ω).1.val.2.2)

include hx hmem floor hnull hin hstart hrel hpulse in
theorem replayView_actual :
    ∀ᵐ ω ∂μ, E.observed.release () ω false = 0 →
      replayView hI inp (x ω) (originalDrivers μ B ω) = actualView E ω := by
  have hm := measurable_memoryLabel.comp
    (measurable_subtype_coe.comp hx.fst).snd.snd
  have hp (ω : Ω) (i : Fin N) : E.observed.pulseRemaining () ω i =
      if memoryLabel (x ω).1.val.2.2 = some i then E.observed.release () ω true else 0 := by
    rw [hpulse, hrel, focusPulse_eq]
  filter_upwards [physicalReplay_original hI inp H E hmem floor hnull (fun ω ↦ (x ω).2)
    hx.snd hin _ hm hp, hstart] with ω hp hs hv
  have htrue := hrel ω
  rw [hs] at hp
  have hpath : (replayView hI inp (x ω) (originalDrivers μ B ω)).1 = (actualView E ω).1 := by
    change physicalReplay hI inp H _ _ _ _ _ = _
    rw [← htrue]
    exact hp
  refine Prod.ext hpath (funext fun c ↦ ?_)
  change (carriedPathRecord I.reads I.pause hI.pause_positive _ H.coe_nonneg
    (replayView hI inp (x ω) (originalDrivers μ B ω)).1 c) =
      (E.observed.records H ω () c).val
  have hrelease : E.observed.release () ω =
      fun b ↦ if b then focusDebt (I.pause true) (x ω).1.val.2.2 else 0 := by
    funext b
    cases b
    · exact hv
    · exact htrue
  rw [hpath, ← hrelease]
  subst I
  rfl

end Actual
end
end MindFormal.A1553NativeStopping
