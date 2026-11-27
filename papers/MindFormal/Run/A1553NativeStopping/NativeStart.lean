/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Canon
import MindFormal.Run.A699Shared.CutReflection
import MindFormal.Run.GroupsWorld.InheritedProcess

set_option linter.style.header false

/-! Preparations of the native stopped experiment. The retained focus age starts from the
strict past, so a focus at the onset is selected by the native clock itself. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A1017BlankCoding A1067NativeFlowKernel
open scoped NNReal

variable {N n p q m M : ℕ}

/-- A remembered IV selection, or the absence of any past IV selection. -/
abbrev FocusMemory (N : ℕ) := Unit ⊕ (Fin N × ℝ≥0)

/-- All physical coordinates, including the signed relation and value banks. -/
abbrev PhysicalStart (N n p q : ℕ) := {s : St N n p q // PhysicalMindState s}

/-- Calendar time, physical state and the last focus from the strict past. -/
abbrev AugmentedStart (N n p q : ℕ) := ℝ≥0 × PhysicalStart N n p q × FocusMemory N

/-- The strict-past focus makes IV refractory for exactly its residual pause. -/
def focusDebt (pause : ℝ) : FocusMemory N → ℝ≥0
  | .inl _ => 0
  | .inr (_, age) => (pause - (age : ℝ)).toNNReal

/-- There is at most one inherited one-hot pulse. At expiry it is zero. -/
def focusPulse (pause : ℝ) : FocusMemory N → Fin N → ℝ≥0
  | .inl _, _ => 0
  | .inr (j, age), i => if j = i then (pause - (age : ℝ)).toNNReal else 0

theorem measurable_focusDebt (pause : ℝ) : Measurable (focusDebt (N := N) pause) := by
  apply Measurable.sumElim measurable_const
  exact (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_snd)).real_toNNReal

theorem measurable_focusPulse (pause : ℝ) : Measurable (focusPulse (N := N) pause) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.sumElim measurable_const
  exact Measurable.ite (measurable_fst (measurableSet_singleton i))
    (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_snd)).real_toNNReal
    measurable_const

theorem focusPulse_at_expiry {pause : ℝ} {i : Fin N} {age : ℝ≥0} (ha : pause ≤ age) :
    focusPulse pause (.inr (i, age)) = 0 ∧ focusDebt pause (.inr (i, age)) = 0 := by
  have hz := Real.toNNReal_eq_zero.mpr (sub_nonpos.mpr ha)
  refine ⟨funext fun j ↦ ?_, hz⟩
  change (if i = j then (pause - (age : ℝ)).toNNReal else 0) = 0
  simp [hz]

section Group
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (admission : HSInstanceAdmission I)
  (inputPort : Fin N) (x : Ω → AugmentedStart N n p q) (z : Ω → unitInterval)
  (hx : Measurable[ℱ 0] x) (hz : Measurable[ℱ 0] z)

/-- The time-zero preparation contains no past action. The command is the actual
constant receipt of the prescribed intervention at its designated sensed port. -/
def enteringGroup : PrimitiveGroup μ ℱ Unit (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ Fin p)
    (fun _ ↦ Fin q) (Fin m) where
  member _ := I
  admission _ := admission
  start _ ω := (x ω).2.1
  start_measurable _ := (measurable_subtype_coe.comp hx.snd.fst).stronglyMeasurable
  start_physical _ := .of_forall fun ω ↦ (x ω).2.1.property
  release _ ω c := if c then focusDebt (I.pause true) (x ω).2.2 else 0
  release_measurable _ := by
    let : MeasurableSpace Ω := ℱ 0
    exact Measurable.of_eval fun c ↦ by
      cases c
      · exact measurable_const
      · exact (measurable_focusDebt (I.pause true)).comp hx.snd.snd
  pulseRemaining _ ω := focusPulse (I.pause true) (x ω).2.2
  pulse_measurable _ := (measurable_focusPulse (I.pause true)).comp hx.snd.snd
  world := choiceWorld inputPort I.sensed (fun ω ↦ z ω) (measurable_subtype_coe.comp hz)
    fun ω ↦ (z ω).2.1

variable [IsProbabilityMeasure μ] [ℱ.IsRightContinuous] {B : Fin m → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- Native continuation from any physical preparation and strict focus memory.
Both native clock histories are constructed by the complete-run solver. -/
def enteringRun : NExp hB N n p q :=
  A897NativeProbability.LocalComplete.completeRun hnull
    (enteringGroup I admission inputPort x z hx hz)

theorem enteringRun_floor : A674GeneralNoise.FloorOnly
    (enteringRun I admission inputPort x z hx hz hB hnull) :=
  A897NativeProbability.LocalComplete.complete_floorOnly _

theorem enteringRun_start :
    ∀ᵐ ω ∂μ, (enteringRun I admission inputPort x z hx hz hB hnull).observed.path () 0 ω =
      (x ω).2.1 := by
  filter_upwards [A897NativeProbability.allHorizonObserved_start (hB := hB) hnull
    (enteringGroup I admission inputPort x z hx hz)] with ω h
  exact h ()

theorem enteringRun_input (t : ℝ≥0) (ω : Ω) :
    (enteringRun I admission inputPort x z hx hz hB hnull).observed.input t ω () =
      choiceInput inputPort I.sensed (z ω) := rfl

end Group

/-- Record the actual V content through an arbitrary finite grouping. -/
def groupChoice (mark : Fin N → Fin M) (H : ℝ≥0) (s : ActionSlot (Fin N)) : ChoiceRecord M H :=
  match s.2 with
  | .inl j => if s.1 ≤ H then .inr (mark j, projIcc (0 : ℝ) (H : ℝ) H.2 s.1) else .inl ()
  | .inr _ => .inl ()

theorem measurable_groupChoice (mark : Fin N → Fin M) (H : ℝ≥0) :
    Measurable (groupChoice mark H) := by
  refine measurable_from_prod_countable_left fun y ↦ ?_
  rcases y with j | u
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_inr.comp (measurable_const.prodMk (continuous_projIcc.measurable)))
      measurable_const
  · exact measurable_const

theorem groupChoice_closed (mark : Fin N → Fin M) (H : ℝ≥0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (H : ℝ)) (i : Fin N) :
    groupChoice mark H (t, .inl i) = .inr (mark i, ⟨t, ht⟩) := by
  have he : projIcc (0 : ℝ) (H : ℝ) H.2 t = ⟨t, ht⟩ := projIcc_of_mem H.2 ht
  simp [groupChoice, ht.2, he]

end
end MindFormal.A1553NativeStopping
