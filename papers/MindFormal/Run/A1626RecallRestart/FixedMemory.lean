/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.Cut
import MindFormal.Run.A1553NativeStopping.Memory

set_option linter.style.header false

namespace MindFormal.A1626RecallRestart.Fixed
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RetainedClock A699Shared A759CompleteRestart
  A764RetentionMonotone A1553NativeStopping A1067NativeFlowKernel
open scoped NNReal

variable {N n p q m : ℕ}

/-- At a known boundary an age specifies the event time. The empty case means no past event. -/
abbrev ActionAge := Unit ⊕ ℝ≥0
abbrev Memory (N : ℕ) := FocusMemory N × ActionAge
abbrev State (N n p q : ℕ) := St N n p q × Memory N

def ageOnly : FocusMemory N → ActionAge := Sum.map id Prod.snd
def labelAge (anchor : Fin N) : ActionAge → FocusMemory N := Sum.map id (anchor, ·)

theorem measurable_ageOnly : Measurable (ageOnly (N := N)) :=
  measurable_id.sumMap measurable_snd

theorem measurable_labelAge (anchor : Fin N) : Measurable (labelAge anchor) :=
  measurable_id.sumMap (measurable_const.prodMk measurable_id)

def memoryMark (anchor : Fin N) (M : Memory N) (b : Bool) : FocusMemory N :=
  if b then M.1 else labelAge anchor M.2

theorem measurable_memoryMark (anchor : Fin N) (b : Bool) :
    Measurable (fun M : Memory N ↦ memoryMark anchor M b) := by
  cases b
  · exact (measurable_labelAge anchor).comp measurable_snd
  · exact measurable_fst

private theorem debt_relabel (anchor : Fin N) (ρ : ℝ) (a : FocusMemory N) :
    focusDebt ρ (labelAge anchor (ageOnly a)) = focusDebt ρ a := by
  rcases a with _ | ⟨i,d⟩ <;> rfl

private theorem advance_relabel (anchor : Fin N) (a : FocusMemory N) (t : ℝ≥0)
    (h : FiniteActionHistory (Fin N)) :
    ageOnly (advanceMemory (labelAge anchor (ageOnly a)) t h) = ageOnly (advanceMemory a t h) := by
  by_cases hn : nextIndex h = 0
  · rcases a with _ | ⟨i,d⟩ <;> simp [ageOnly, labelAge, advanceMemory, hn]
  · simp only [advanceMemory, hn, ite_false]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q)

/-- Identification of the two initial clock records with the entering native releases and pulse. -/
structure Preparation (anchor : Fin N) where
  memory : Ω → Memory N
  known : Measurable[F 0] memory
  release : ∀ ω b, E.observed.release () ω b =
    focusDebt ((E.observed.member ()).pause b) (memoryMark anchor (memory ω) b)
  pulse : ∀ ω, E.observed.pulseRemaining () ω =
    focusPulse ((E.observed.member ()).pause true) (memory ω).1

variable {E} {anchor : Fin N} (P : Preparation E anchor)

/-- Read the latest strictly earlier event, retaining inherited times on an empty prefix. -/
def markAt (c : ℝ≥0) (ω : Ω) (b : Bool) : FocusMemory N :=
  advanceMemory (memoryMark anchor (P.memory ω) b) c
    (actionPast c (E.observed.records c ω () b).val)

def stateAt (c : ℝ≥0) (ω : Ω) : State N n p q :=
  (E.observed.path () c ω, markAt P c ω true, ageOnly (markAt P c ω false))

theorem mark_known (c : ℝ≥0) (b : Bool) : Measurable[F c] (fun ω ↦ markAt P c ω b) := by
  have h₁ := P.known.mono (F.mono (zero_le : 0 ≤ c)) le_rfl
  have h₂ := E.observed.measurable_records c
  let : MeasurableSpace Ω := F c
  exact measurable_advanceMemory
    ((measurable_memoryMark anchor b).comp h₁) measurable_const
    (actionPast_measurable.comp (measurable_const.prodMk (measurable_subtype_coe.comp
      ((measurable_pi_apply b).comp ((measurable_pi_apply ()).comp h₂)))))

theorem state_known (c : ℝ≥0) : Measurable[F c] (stateAt P c) :=
  (E.observed.adapted () c).measurable.prodMk
    ((mark_known P c true).prodMk (measurable_ageOnly.comp (mark_known P c false)))

theorem mark_decodes (c : ℝ≥0) (ω : Ω) (b : Bool) :
    cutRelease E.observed (fun _ ↦ c) () ω b =
      focusDebt ((E.observed.member ()).pause b) (markAt P c ω b) ∧
      (b = true → cutPulse E.observed (fun _ ↦ c) () ω =
        focusPulse ((E.observed.member ()).pause b) (markAt P c ω b)) := by
  let h := (E.observed.records c ω () b).val
  have hb (j : ℕ) (i : Fin N) (hi : ((actionPast c h).val j).2 = .inl i) :
      ((actionPast c h).val j).1 ≤ (c : ℝ) := by
    rw [strictPast_occupied _ _ hi]
    exact ((strictPast_slot _ _ _ _).mp hi).1.le
  have hr (j : ℕ) (i : Fin N) (hi : ((actionPast c h).val j).2 = .inl i) :
      (focusDebt ((E.observed.member ()).pause b) (memoryMark anchor (P.memory ω) b) : ℝ) ≤
        ((actionPast c h).val j).1 := by
    rw [← P.release ω b, strictPast_occupied _ _ hi]
    have hs := ((strictPast_slot _ _ _ _).mp hi).2
    change (((E.observed.records c ω () b).val.val j).2) = .inl i at hs
    change _ ≤ ((E.observed.records c ω () b).val.val j).1
    rw [E.observed.native_record_slot c ω () b j] at hs ⊢
    cases he : (E.observed.nativeSearch c ω () b j).event with
    | none => rw [he] at hs; contradiction
    | some a =>
      exact (le_max_right _ _).trans ((E.observed.nativeSearch c ω () b j).attained a.1 a.2 he).1
  obtain ⟨hd, hp⟩ := advanceMemory_decode _ (E.observed.pause_positive () b) _ c _ hb hr
  constructor
  · simpa only [cutRelease, P.release, markAt, h] using hd.symm
  · rintro rfl
    simpa only [cutPulse, P.pulse, markAt, h, memoryMark, ite_true] using hp.symm

theorem release_at (c : ℝ≥0) (ω : Ω) (b : Bool) :
    (elapsed E c).observed.release () ω b = focusDebt ((E.observed.member ()).pause b)
        (memoryMark anchor (stateAt P c ω).2 b) := by
  cases b
  · exact (mark_decodes P c ω false).1.trans (debt_relabel anchor _ _).symm
  · exact (mark_decodes P c ω true).1

theorem pulse_at (c : ℝ≥0) (ω : Ω) : (elapsed E c).observed.pulseRemaining () ω =
    focusPulse ((E.observed.member ()).pause true) (stateAt P c ω).2.1 :=
  (mark_decodes P c ω true).2 rfl

theorem mark_compose (c L : ℝ≥0) (ω : Ω) (b : Bool) :
    advanceMemory (markAt P c ω b) L
      (actionPast L ((elapsed E c).observed.records L ω () b).val) = markAt P (c + L) ω b := by
  let D := (E.observed.records (c + L) ω () b).val
  have hd : ChronologicalHistory D := (E.observed.records (c + L) ω () b).property
  have hj : joinHistory c (actionPast c D) (actionPast L (onsetHistory c D)) =
      actionPast ((c + L : ℝ≥0) : ℝ) D := by
    conv_rhs => rw [← joinHistory_strict_onset hd (c : ℝ), NNReal.coe_add,
      ← joinHistory_past, actionPast_join_window _ _ L.coe_nonneg _ _ (strict_before_or_empty _ _)]
  unfold markAt
  rw [strict_records_horizon E.observed c L ω () b]
  change advanceMemory _ L (actionPast _ ((cutObserved E.observed (const_stopping c)).records
    L ω () b).val) = _
  rw [cut_native_records]
  exact (advanceMemory_compose _ c L _ _ fun j i hi ↦
    ((strict_onset_valid hd (c : ℝ)).2.1 j i hi).le).trans (congrArg _ hj)

def finishMemory (anchor : Fin N) (M : Memory N) (L : ℝ≥0)
    (records : Bool → FiniteActionHistory (Fin N)) : Memory N :=
  (advanceMemory M.1 L (actionPast L (records true)),
    ageOnly (advanceMemory (labelAge anchor M.2) L (actionPast L (records false))))

theorem finish_actual (c L : ℝ≥0) (ω : Ω) : finishMemory anchor (stateAt P c ω).2 L
    (fun b ↦ ((elapsed E c).observed.records L ω () b).val) = (stateAt P (c + L) ω).2 :=
  Prod.ext (mark_compose P c L ω true)
    ((advance_relabel anchor _ _ _).trans (congrArg ageOnly (mark_compose P c L ω false)))

end
end MindFormal.A1626RecallRestart.Fixed
