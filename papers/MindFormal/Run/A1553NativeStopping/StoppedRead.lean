/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.Stabilize
import MindFormal.Run.A1553NativeStopping.Memory
import MindFormal.Tools.A1553NativeStopping.BackwardMoments

set_option linter.style.header false

/-! View the complete physical path and closed native histories through the
first V event. The isolated value of a deferred record is absorbing. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ContinuousMap A1067NativeFlowKernel
  A1017BlankCoding
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {N n p q m M : ℕ} {H : ℝ≥0}

abbrev LiveStart (H : ℝ≥0) (N n p q : ℕ) :=
  {a : AugmentedStart N n p q // a.1 ≤ H} × unitInterval

abbrev NativeState (H : ℝ≥0) (N n p q M : ℕ) :=
  LiveStart H N n p q ⊕ ChoiceRecord M H

abbrev NativeView (H : ℝ≥0) (N n p q : ℕ) :=
  PhasePath H N n p q × (Bool → FiniteActionHistory (Fin N))

def remaining (x : LiveStart H N n p q) : ℝ≥0 := H - x.1.val.1

theorem measurable_remaining :
    Measurable (remaining (H := H) (N := N) (n := n) (p := p) (q := q)) :=
  continuous_nnsub.measurable.comp
    (measurable_const.prodMk (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)))

theorem remaining_le (x : LiveStart H N n p q) : remaining x ≤ H := tsub_le_self

/-- The clock read at a closed elapsed deadline. -/
def firstSlot (d : ℝ≥0) (h : FiniteActionHistory (Fin N)) : ActionSlot (Fin N) :=
  (censorHistory d h).val 0

theorem measurable_firstSlot {U : Type*} [MeasurableSpace U] {d : U → ℝ≥0}
    {h : U → FiniteActionHistory (Fin N)} (hd : Measurable d) (hh : Measurable h) :
    Measurable (fun u ↦ firstSlot (d u) (h u)) :=
  ((measurable_pi_apply 0).comp measurable_subtype_coe).comp
    (measurable_censorHistory.comp (hd.withTop_coe.prodMk hh))

theorem firstSlot_censor (d t : ℝ≥0) (h : FiniteActionHistory (Fin N)) :
    firstSlot d (censorHistory t h) = firstSlot t (censorHistory d h) := by
  simp only [firstSlot, censorHistory_censorHistory, min_comm]

theorem firstSlot_known {d t : ℝ≥0} {h : FiniteActionHistory (Fin N)}
    (hh : ChronologicalHistory h) (ht : phaseHit d (firstSlot d h) ≤ t) :
    firstSlot t (censorHistory d h) = firstSlot d h := by
  let s := firstSlot d h
  rw [firstSlot, censorHistory_val]
  change (if slotTime s ≤ (t : WithTop ℝ≥0) then s else _) = s
  have he : s = if slotTime (h.val 0) ≤ (d : WithTop ℝ≥0) then h.val 0 else
      emptyActionSlot (Fin N) := censorHistory_val _ _ _
  by_cases hl : slotTime (h.val 0) ≤ (d : WithTop ℝ≥0)
  · rw [ite_eq_left hl] at he
    rw [he]
    rcases hs : (h.val 0).2 with j | u
    · have hd : (h.val 0).1.toNNReal ≤ d := WithTop.coe_le_coe.mp hl
      change phaseHit d s ≤ t at ht
      rw [he, phaseHit, hs, min_eq_right hd] at ht
      exact ite_eq_left (WithTop.coe_le_coe.mpr ht)
    · rw [hh.2.2.2 0 (by cases u; exact hs)]
      split_ifs <;> rfl
  · rw [ite_eq_right hl] at he
    rw [he]
    split_ifs <;> rfl

/-- Translate an elapsed closed event to its absolute calendar and apply the
designated finite grouping. -/
def viewRecord (mark : Fin N → Fin M) (x : LiveStart H N n p q)
    (v : NativeView H N n p q) : ChoiceRecord M H :=
  groupChoice mark H (shiftActionSlot (x.1.val.1 : ℝ) (firstSlot (remaining x) (v.2 false)))

def viewDuration (x : LiveStart H N n p q) (v : NativeView H N n p q) : ℝ≥0 :=
  phaseHit (remaining x) (firstSlot (remaining x) (v.2 false))

theorem measurable_viewDuration {U : Type*} [MeasurableSpace U] {x : U → LiveStart H N n p q}
    {v : U → NativeView H N n p q} (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun u ↦ viewDuration (x u) (v u)) := by
  classical
  let sl (u : U) := firstSlot (remaining (x u)) ((v u).2 false)
  have hd := measurable_remaining.comp hx
  have hs : Measurable sl := measurable_firstSlot hd ((measurable_pi_apply false).comp hv.snd)
  have hS : MeasurableSet {u | (sl u).2 ≠ Sum.inr ()} :=
    (hs.snd (measurableSet_singleton (Sum.inr ()))).compl
  have he : (fun u ↦ viewDuration (x u) (v u)) =
      fun u ↦ if (sl u).2 ≠ Sum.inr () then min (remaining (x u)) (sl u).1.toNNReal
        else remaining (x u) := by
    funext u
    change phaseHit (remaining (x u)) (sl u) = _
    rcases h : (sl u).2 with j | z
    · simp [phaseHit, h]
    · cases z
      simp [phaseHit, h]
  rw [he]
  exact (hd.min hs.fst.real_toNNReal).ite hS hd

theorem measurable_viewRecord (mark : Fin N → Fin M) {U : Type*} [MeasurableSpace U]
    {x : U → LiveStart H N n p q} {v : U → NativeView H N n p q}
    (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun u ↦ viewRecord mark (x u) (v u)) :=
  (measurable_groupChoice mark H).comp (A699Shared.shiftActionSlot_measurable.comp
    (((measurable_coe_nnreal_real.comp (measurable_fst.comp
      (measurable_subtype_coe.comp hx.fst)))).prodMk
      (measurable_firstSlot (measurable_remaining.comp hx)
        ((measurable_pi_apply false).comp hv.snd))))

/-- At a bounded cut the focus memory uses the strict past. A focus at the cut
belongs to the closed continuation on its right. -/
def advanceLive (x : LiveStart H N n p q) (t : ℝ≥0) (s : St N n p q)
    (h : FiniteActionHistory (Fin N)) : LiveStart H N n p q :=
  (⟨(min H (x.1.val.1 + t), physicalRetract s,
      advanceMemory x.1.val.2.2 t (actionPast (t : ℝ) h)), min_le_left _ _⟩, x.2)

theorem measurable_advanceLive {U : Type*} [MeasurableSpace U] {x : U → LiveStart H N n p q}
    {t : U → ℝ≥0} {s : U → St N n p q} {h : U → FiniteActionHistory (Fin N)}
    (hx : Measurable x) (ht : Measurable t) (hs : Measurable s) (hh : Measurable h) :
    Measurable (fun u ↦ advanceLive (x u) (t u) (s u) (h u)) := by
  have hA := measurable_subtype_coe.comp hx.fst
  have hc : Measurable (fun u ↦ min H ((x u).1.val.1 + t u)) :=
    measurable_const.min (hA.fst.add ht)
  exact (hc.prodMk ((continuous_physicalRetract.measurable.comp hs).prodMk
    (measurable_advanceMemory hA.snd.snd ht (actionPast_measurable.comp
      ((measurable_coe_nnreal_real.comp ht).prodMk hh))))).subtype_mk.prodMk hx.snd

def viewState (mark : Fin N → Fin M) (x : LiveStart H N n p q)
    (v : NativeView H N n p q) (t : ℝ≥0) : NativeState H N n p q M :=
  if t < viewDuration x v then .inl (advanceLive x t (v.1 (phaseTime H t)) (v.2 true))
  else .inr (viewRecord mark x v)

theorem measurable_viewState (mark : Fin N → Fin M) {U : Type*} [MeasurableSpace U]
    {x : U → LiveStart H N n p q} {v : U → NativeView H N n p q} {t : U → ℝ≥0}
    (hx : Measurable x) (hv : Measurable v) (ht : Measurable t) :
    Measurable (fun u ↦ viewState mark (x u) (v u) (t u)) :=
  (measurable_inl.comp (measurable_advanceLive hx ht
    (continuous_eval.measurable.comp (hv.fst.prodMk ((continuous_phaseTime H).measurable.comp ht)))
    ((measurable_pi_apply true).comp hv.snd))).ite
    (measurableSet_lt ht (measurable_viewDuration hx hv))
    (measurable_inr.comp (measurable_viewRecord mark hx hv))

variable {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  (hI : HSInstanceAdmission I) (inp : Fin N)

/-- The native Borel read with entering focus release, and an unset V clock. -/
def replayView (x : LiveStart H N n p q) (w : WienerBank m) : NativeView H N n p q :=
  let a := x.1.val
  let r := focusDebt (I.pause true) a.2.2
  let P := physicalReplay hI inp H r (memoryLabel a.2.2) a.2.1 x.2 w
  (P, fun c ↦ (carriedPathRecord I.reads I.pause hI.pause_positive
    (fun b ↦ if b then r else 0) H.coe_nonneg P c))

theorem measurable_replayView {U : Type*} [MeasurableSpace U] {x : U → LiveStart H N n p q}
    {w : U → WienerBank m} (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun u ↦ replayView hI inp (x u) (w u)) := by
  have ha := measurable_subtype_coe.comp hx.fst
  have hm := ha.snd.snd
  have hr := (measurable_focusDebt (I.pause true)).comp hm
  have hP := measurable_physicalReplay hI inp H hr (measurable_memoryLabel.comp hm)
    (measurable_subtype_coe.comp ha.snd.fst) (measurable_subtype_coe.comp hx.snd) hw
  have hR : Measurable (fun u (b : Bool) ↦
      if b then focusDebt (I.pause true) (x u).1.val.2.2 else 0) :=
    Measurable.of_eval (fun b ↦ by cases b; exacts [measurable_const, hr])
  exact hP.prodMk (Measurable.of_eval (fun c ↦
    measurable_carriedPathRecord I.reads I.pause hI.pause_positive H.coe_nonneg _ hR hP c))

theorem measurable_splitStart {U X Y L Z : Type*} [MeasurableSpace U] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace L] [MeasurableSpace Z]
    {a : X × U → Z} {b : L × U → Z} (ha : Measurable a) (hb : Measurable b)
    {state : Y → X ⊕ L} {u : Y → U} (hs : Measurable state) (hu : Measurable u) :
    Measurable (fun y ↦ match state y with | .inl x => a (x,u y) | .inr l => b (l,u y)) := by
  have h := (ha.sumElim hb).comp
    ((MeasurableEquiv.sumProdDistrib X L U).measurable.comp (hs.prodMk hu))
  convert h using 1
  funext y
  cases he : state y <;> simp [Function.comp_def, MeasurableEquiv.sumProdDistrib, he]

/-- Every admissible state has a Borel section of the stopped native path. -/
def nativeFamily (mark : Fin N → Fin M) :
    StoppedFamily (NativeState H N n p q M) (WienerBank m) (ChoiceRecord M H) H where
  state u := match u.1.1 with
    | .inl x => viewState mark x (replayView hI inp x u.1.2) u.2.toNNReal
    | .inr r => .inr r
  state_measurable := by
    have h := measurable_splitStart
      (U := WienerBank m × ℝ)
      (state := fun u : (NativeState H N n p q M × WienerBank m) × ℝ ↦ u.1.1)
      (measurable_viewState mark measurable_fst
        (measurable_replayView hI inp measurable_fst measurable_snd.fst)
        measurable_snd.snd.real_toNNReal)
      (measurable_inr.comp measurable_fst) measurable_fst.fst
      (measurable_fst.snd.prodMk measurable_snd)
    convert h using 1
    funext u
    rcases u with ⟨⟨x | r,w⟩,s⟩ <;> rfl
  duration u := match u.1 with
    | .inl x => viewDuration x (replayView hI inp x u.2)
    | .inr _ => 0
  duration_measurable := by
    have h := measurable_splitStart (U := WienerBank m)
      (state := fun u : NativeState H N n p q M × WienerBank m ↦ u.1)
      (measurable_coe_nnreal_real.comp (measurable_viewDuration measurable_fst
        (measurable_replayView hI inp measurable_fst measurable_snd)))
      (measurable_const (a := (0 : ℝ))) measurable_fst measurable_snd
    convert h using 1
    funext u
    rcases u with ⟨x | r,w⟩ <;> rfl
  duration_mem u := by
    rcases u with ⟨x | r, w⟩
    · exact ⟨NNReal.coe_nonneg _, (phaseHit_le _).trans (remaining_le x)⟩
    · exact ⟨le_rfl, H.coe_nonneg⟩
  record u := match u.1 with
    | .inl x => viewRecord mark x (replayView hI inp x u.2)
    | .inr r => r
  record_measurable := by
    have h := measurable_splitStart (U := WienerBank m)
      (state := fun u : NativeState H N n p q M × WienerBank m ↦ u.1)
      (measurable_viewRecord mark measurable_fst
        (measurable_replayView hI inp measurable_fst measurable_snd))
      (show Measurable (fun u : ChoiceRecord M H × WienerBank m ↦ u.1) from measurable_fst)
      measurable_fst measurable_snd
    convert h using 1
    funext u
    rcases u with ⟨x | r,w⟩ <;> rfl

end
end MindFormal.A1553NativeStopping
