/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A961NativeCoding.World
import MindFormal.Tools.A1017BlankCoding.SumBorel
set_option linter.style.header false

/-! Paper 3b's choice experiment (P3-21 §1, P3-24 §1) on EQUATIONS' mind. A sensed input content
receives the actual constant command `z`; every other content receives nothing. Attention is hidden.
The record is the first native action through the inclusive deadline `H`: its recorded label and
its time, or the isolated deferral record when no action occurs by `H`. The recorded labels are the
output contents, named by an injective labelling whose range is the output set; any further
contents are hidden.

A choice learner is one finite admitted instance (finitely many original sources), its input
content, its labelling and one common preparation. It realizes a record law at a command when, on
some Brownian ground, a complete native experiment of that instance (activity reflected at zero
only, empty entering records) whose start has the preparation's law and whose input is the
command has that law as the law of its first-action record. The countable instrument asks this at
every command of `{0} ∪ {2⁻ʲ : j ≥ 1}`; the randomized instrument draws the command from a fixed law
at time zero, independently of the start, and observes command and record jointly. The full and
wholly blank images collect every realized family. -/

namespace MindFormal.A1017BlankCoding
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A961NativeCoding
open scoped NNReal ENNReal

/-- **The choice input**: the command on the input content when it is sensed, nothing elsewhere. -/
def choiceInput {N : ℕ} (inp : Fin N) (sensed : Finset (Fin N)) (z : ℝ) : Fin N → ℝ :=
  fun i ↦ if i ∈ sensed ∧ i = inp then z else 0

theorem choiceInput_nonneg {N : ℕ} (inp : Fin N) (sensed : Finset (Fin N)) {z : ℝ} (hz : 0 ≤ z)
    (i : Fin N) : 0 ≤ choiceInput inp sensed z i := by
  unfold choiceInput
  split_ifs
  exacts [hz, le_rfl]

theorem abs_choiceInput_le {N : ℕ} (inp : Fin N) (sensed : Finset (Fin N)) {z : ℝ} (hz : 0 ≤ z)
    (i : Fin N) : |choiceInput inp sensed z i| ≤ z := by
  rw [abs_of_nonneg (choiceInput_nonneg inp sensed hz i)]
  unfold choiceInput
  split_ifs
  exacts [le_rfl, hz]

theorem choiceInput_off {N : ℕ} (inp : Fin N) {sensed : Finset (Fin N)} (z : ℝ) {i : Fin N}
    (hi : i ∉ sensed) : choiceInput inp sensed z i = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi

theorem measurable_choiceInput {N : ℕ} (inp : Fin N) (sensed : Finset (Fin N)) :
    Measurable (choiceInput inp sensed) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  unfold choiceInput
  exact Measurable.ite (MeasurableSet.const _) measurable_id measurable_const

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {N : ℕ}

/-- **The choice world** on a ground carrying a nonnegative command known at time zero. It does
not read the action history. -/
def choiceWorld (inp : Fin N) (sensed : Finset (Fin N)) (cmd : Ω → ℝ)
    (hcmd : Measurable[ℱ 0] cmd) (hcmd0 : ∀ ω, 0 ≤ cmd ω) :
    PrimitiveWorld (A := Unit) (N := fun _ ↦ N) μ ℱ (fun _ ↦ sensed) where
  emit _ _ ω _ := choiceInput inp sensed (cmd ω)
  joint := by
    have h : Measurable fun p : ℝ≥0 × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦ cmd p.2.2 :=
      (hcmd.mono (ℱ.le 0) le_rfl).comp (measurable_snd.comp measurable_snd)
    exact Measurable.of_eval fun _ ↦ (measurable_choiceInput inp sensed).comp h
  progressive t := by
    let : MeasurableSpace Ω := ℱ t
    have h : Measurable fun p : Iic t × (ActionHistories Unit (fun _ ↦ N) × Ω) ↦ cmd p.2.2 :=
      (hcmd.mono (ℱ.mono zero_le) le_rfl).comp (measurable_snd.comp measurable_snd)
    exact Measurable.of_eval fun _ ↦ (measurable_choiceInput inp sensed).comp h
  common_bound := Filter.Eventually.of_forall fun ω _ _ ↦ by
    refine ⟨cmd ω, hcmd0 ω, fun t _ ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg (hcmd0 ω)).mpr fun _ ↦
      (pi_norm_le_iff_of_nonneg (hcmd0 ω)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_choiceInput_le inp sensed (hcmd0 ω) i
  nonnegative _ _ ω := fun _ i ↦ choiceInput_nonneg inp sensed (hcmd0 ω) i
  off_sensed _ _ _ _ _ hi := choiceInput_off inp _ hi

/-! ### The record -/

/-- **The choice record space**: the isolated deferral record, or a recorded label with a time in
`[0, H]`. -/
abbrev ChoiceRecord (M : ℕ) (H : ℝ≥0) := Unit ⊕ (Fin M × Icc (0 : ℝ) H)

open Classical in
/-- The recorded label of an output content. -/
def labelOf {M : ℕ} (lab : Fin M → Fin N) (j : Fin N) : Option (Fin M) :=
  if h : ∃ k, lab k = j then some h.choose else none

theorem labelOf_lab {M : ℕ} {lab : Fin M → Fin N} (hlab : Function.Injective lab) (k : Fin M) :
    labelOf lab (lab k) = some k := by
  have h : ∃ k', lab k' = lab k := ⟨k, rfl⟩
  simp only [labelOf, h, dite_true]
  exact congrArg some (hlab h.choose_spec)

/-- **The first-action record of a native action history**: the label and time of its first slot
when that slot holds a recorded action at or before `H`, the deferral record otherwise. -/
def firstChoice {M : ℕ} (lab : Fin M → Fin N) (H : ℝ≥0) (s : ActionSlot (Fin N)) :
    ChoiceRecord M H :=
  match s.2 with
  | .inl j =>
    match labelOf lab j with
    | some k => if s.1 ≤ H then .inr (k, projIcc (0 : ℝ) (H : ℝ) H.2 s.1) else .inl ()
    | none => .inl ()
  | .inr _ => .inl ()

theorem measurable_firstChoice {M : ℕ} (lab : Fin M → Fin N) (H : ℝ≥0) :
    Measurable (firstChoice lab H) := by
  refine measurable_from_prod_countable_left fun y ↦ ?_
  rcases y with j | u
  · simp only [firstChoice]
    cases labelOf lab j with
    | none => exact measurable_const
    | some k =>
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        (measurable_inr.comp (measurable_const.prodMk (continuous_projIcc.measurable)))
        measurable_const
  · exact measurable_const

/-- The first action slot of a history. -/
def slot0 (h : FiniteActionHistory (Fin N)) : ActionSlot (Fin N) := h.val 0

theorem measurable_slot0 : Measurable (slot0 (N := N)) :=
  (measurable_pi_apply 0).comp measurable_subtype_coe

/-! ### Native realizations -/

/-- **A native realization of one record law at command `z`.** -/
structure ChoiceRealization {N n p q m M : ℕ} (I : EquationInstance N n (Fin p) (Fin q) (Fin m))
    (inp : Fin N) (lab : Fin M → Fin N) (H : ℝ≥0)
    (prep : Measure (MindState (Fin N) n (Fin p) (Fin q))) (z : ℝ) (Q : Measure (ChoiceRecord M H))
    extends NativeGround I prep where
  input : ∀ t ω i, E.observed.input t ω () i = choiceInput inp I.sensed z i
  record : μ.map (fun ω ↦ firstChoice lab H (slot0 (E.observed.records H ω () false).val)) = Q

/-- **A native realization of one joint law of command and record**, the command drawn from `cmd`
at time zero, independently of the start. -/
structure ChoiceJointRealization {N n p q m M : ℕ}
    (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (inp : Fin N) (lab : Fin M → Fin N)
    (H : ℝ≥0) (prep : Measure (MindState (Fin N) n (Fin p) (Fin q))) (cmd : Measure unitInterval)
    (Q : Measure (unitInterval × ChoiceRecord M H)) extends NativeGround I prep where
  command : Ω → unitInterval
  command_known : Measurable[ℱ 0] command
  input : ∀ t ω i, E.observed.input t ω () i = choiceInput inp I.sensed (command ω) i
  law : μ.map command = cmd
  command_indep : IndepFun command (fun ω ↦ E.observed.path () 0 ω) μ
  record : μ.map (fun ω ↦ (command ω,
    firstChoice lab H (slot0 (E.observed.records H ω () false).val))) = Q

/-- **A choice learner**: one finite architecture with finitely many original sources, its
instance, its input content, its labelling of the outputs and its common preparation. -/
structure CLearner (M : ℕ) where
  N : ℕ
  n : ℕ
  p : ℕ
  q : ℕ
  m : ℕ
  inst : EquationInstance N n (Fin p) (Fin q) (Fin m)
  inp : Fin N
  lab : Fin M → Fin N
  prep : ProbabilityMeasure (MindState (Fin N) n (Fin p) (Fin q))

namespace CLearner
variable {M : ℕ}

/-- EQUATIONS' admission; the input content is sensed; the labelling names the outputs once each. -/
def Admitted (L : CLearner M) : Prop :=
  InstanceAdmission L.inst ∧ L.inp ∈ L.inst.sensed ∧ Function.Injective L.lab ∧
    ∀ j, L.inst.reads.outputs j = true ↔ j ∈ range L.lab

/-- The entire state starts at zero. -/
def Blank (L : CLearner M) : Prop :=
  (L.prep : Measure (MindState (Fin L.N) L.n (Fin L.p) (Fin L.q))) = Measure.dirac 0

/-- The learner realizes a point of the countable instrument. -/
def RealizesCt (L : CLearner M) (H : ℝ≥0)
    (Q : CountableInstrument (Option ℕ) (ChoiceRecord M H)) : Prop :=
  ∀ k, Nonempty (ChoiceRealization L.inst L.inp L.lab H (L.prep : Measure _) (queryCommand k)
    (Q k : Measure (ChoiceRecord M H)))

/-- The learner realizes a point of the randomized instrument. -/
def RealizesJt (L : CLearner M) (H : ℝ≥0) (cmd : ProbabilityMeasure unitInterval)
    (Q : JointFactor (V := ChoiceRecord M H) cmd) : Prop :=
  Nonempty (ChoiceJointRealization L.inst L.inp L.lab H (L.prep : Measure _)
    (cmd : Measure unitInterval) (Q.1 : Measure (unitInterval × ChoiceRecord M H)))

end CLearner

/-- **The full native choice image on the countable instrument**, with a restriction. -/
def imageCtC (M : ℕ) (H : ℝ≥0) (R : CLearner M → Prop) :
    Set (CountableInstrument (Option ℕ) (ChoiceRecord M H)) :=
  {Q | ∃ L : CLearner M, L.Admitted ∧ R L ∧ L.RealizesCt H Q}

/-- **The full native choice image on the randomized instrument**, with a restriction. -/
def imageJtC (M : ℕ) (H : ℝ≥0) (cmd : ProbabilityMeasure unitInterval) (R : CLearner M → Prop) :
    Set (JointFactor (V := ChoiceRecord M H) cmd) :=
  {Q | ∃ L : CLearner M, L.Admitted ∧ R L ∧ L.RealizesJt H cmd Q}

end
end MindFormal.A1017BlankCoding
