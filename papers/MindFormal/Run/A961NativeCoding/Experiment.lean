/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A674GeneralNoise.Continuation
import MindFormal.Tools.A961NativeCoding.ProbabilityPolish
set_option linter.style.header false

/-! Paper 6's judgment experiment (P6-07 §1) on EQUATIONS' mind. Three interface contents, two
reported possibilities and a helper, are sensed contents of a finite architecture. At time zero a
fair case is drawn; before time 1 both reported contents receive `2 + case`, from time 1 the
command; the helper receives `1`, plus `1` once a native action has occurred strictly earlier,
plus the load from time 1. Every other content receives nothing. The record is the case and the
two reported activity paths through time 2, in the unit `χ = 1`.

A learner is one finite admitted instance (finitely many original sources), its interface and one
common preparation. It realizes a record law when, on some Brownian ground, a complete native
experiment of that instance (activity reflected at zero only, empty initial native records) whose
input is this world, whose start has the preparation's law independently of the case, has that
law as the law of its record. The countable instrument asks this at every command of
`{0} ∪ {2⁻ʲ}` and every load of a countable set; the randomized instrument draws the command from
a fixed law, independently of start and case, and observes command and record jointly. The full,
zero-relation and wholly blank images collect every realized family. -/

namespace MindFormal.A961NativeCoding
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal ENNReal

/-- An action history holds at least one action. -/
def HasAction {C : Type*} (h : FiniteActionHistory C) : Prop := ∃ k, (h.val k).2.isLeft

open Classical in
/-- **The judgment world's input** to content `i` at time `t`, for the case, the command `z`,
the load `ℓ` and the strict-past action history `h`. -/
def judgmentInput {N : ℕ} (ι : Fin 3 → Fin N) (sensed : Finset (Fin N)) (case : Bool)
    (z ℓ : ℝ) (t : ℝ≥0) (h : FiniteActionHistory (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ sensed then
    if i = ι 0 ∨ i = ι 1 then (if (t : ℝ) < 1 then 2 + (if case then 1 else 0) else z)
    else if i = ι 2 then
      1 + (if HasAction h then 1 else 0) + (if 1 ≤ (t : ℝ) then ℓ else 0)
    else 0
  else 0

/-- **The record space**: the case and the two reported activity paths on `[0, 2]`. -/
abbrev JudgmentRecord := Bool × C(Icc (0 : ℝ≥0) 2, ℝ≥0 × ℝ≥0)

/-- The record read from a case and a native state path: the reported activities through time 2. -/
def recordOf {N n : ℕ} {T Λ : Type*} (ι : Fin 3 → Fin N) (case : Bool)
    (path : C(ℝ≥0, MindState (Fin N) n T Λ)) : JudgmentRecord :=
  (case, ⟨fun t ↦ ((path t.1 (.inr (.inl (ι 0)))).toNNReal,
      (path t.1 (.inr (.inl (ι 1)))).toNNReal), by fun_prop⟩)

/-- The fair case law. -/
def fairCase : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- A Brownian ground carrying a complete native experiment of one member with finitely many
original sources, activity reflected at zero only and empty initial native records, whose start
has the given law. -/
structure NativeGround {N n p q m : ℕ} (I : EquationInstance N n (Fin p) (Fin q) (Fin m))
    (prep : Measure (MindState (Fin N) n (Fin p) (Fin q))) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  ℱ : Filtration ℝ≥0 mΩ
  B : Fin m → ℝ≥0 → Ω → ℝ
  hB : BrownianFiltration μ ℱ B
  E : CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n) (V := fun _ ↦ Fin p)
    (Λ := fun _ ↦ Fin q) hB
  member : E.observed.member () = I
  floor : A674GeneralNoise.FloorOnly E
  release : ∀ ω c, E.observed.release () ω c = 0
  pulse : ∀ ω i, E.observed.pulseRemaining () ω i = 0
  start : μ.map (fun ω ↦ E.observed.path () 0 ω) = prep

attribute [instance] NativeGround.mΩ NativeGround.prob

namespace NativeGround
variable {N n p q m : ℕ} {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  {prep : Measure (MindState (Fin N) n (Fin p) (Fin q))} (G : NativeGround I prep)

/-- The native state path as a continuous path. -/
def statePath (ω : G.Ω) : C(ℝ≥0, MindState (Fin N) n (Fin p) (Fin q)) :=
  ⟨fun t ↦ G.E.observed.path () t ω, G.E.observed.continuous () ω⟩

/-- The strict-past action history at time `t`. -/
def actionsBefore (t : ℝ≥0) (ω : G.Ω) : FiniteActionHistory (Fin N) :=
  actionPast t (G.E.observed.records ⌈t⌉₊ ω () false).val

end NativeGround

/-- **A native realization of one record law at command `z` and load `ℓ`.** -/
structure PointRealization {N n p q m : ℕ} (I : EquationInstance N n (Fin p) (Fin q) (Fin m))
    (ι : Fin 3 → Fin N) (prep : Measure (MindState (Fin N) n (Fin p) (Fin q))) (z ℓ : ℝ)
    (Q : Measure JudgmentRecord) extends NativeGround I prep where
  case : Ω → Bool
  case_known : Measurable[ℱ 0] case
  input : ∀ t ω i, E.observed.input t ω () i =
    judgmentInput ι I.sensed (case ω) z ℓ t (toNativeGround.actionsBefore t ω) i
  fair : μ.map case = fairCase
  indep : IndepFun case (fun ω ↦ E.observed.path () 0 ω) μ
  record : μ.map (fun ω ↦ recordOf ι (case ω) (toNativeGround.statePath ω)) = Q

/-- **A native realization of one joint law of command and record at load `ℓ`**, the command
drawn from `cmd` at time zero, independently of start and case, and read only from time 1. -/
structure JointRealization {N n p q m : ℕ} (I : EquationInstance N n (Fin p) (Fin q) (Fin m))
    (ι : Fin 3 → Fin N) (prep : Measure (MindState (Fin N) n (Fin p) (Fin q)))
    (cmd : Measure unitInterval) (ℓ : ℝ) (Q : Measure (unitInterval × JudgmentRecord))
    extends NativeGround I prep where
  case : Ω → Bool
  case_known : Measurable[ℱ 0] case
  command : Ω → unitInterval
  command_known : Measurable[ℱ 0] command
  input : ∀ t ω i, E.observed.input t ω () i =
    judgmentInput ι I.sensed (case ω) (command ω) ℓ t (toNativeGround.actionsBefore t ω) i
  fair : μ.map case = fairCase
  law : μ.map command = cmd
  indep : IndepFun case (fun ω ↦ E.observed.path () 0 ω) μ
  command_indep : IndepFun command (fun ω ↦ (case ω, E.observed.path () 0 ω)) μ
  record : μ.map (fun ω ↦ (command ω, recordOf ι (case ω) (toNativeGround.statePath ω))) = Q

/-- **A learner**: one finite architecture with finitely many original sources, its admitted
instance, its interface and its common preparation. -/
structure Learner where
  N : ℕ
  n : ℕ
  p : ℕ
  q : ℕ
  m : ℕ
  inst : EquationInstance N n (Fin p) (Fin q) (Fin m)
  iface : Fin 3 → Fin N
  prep : ProbabilityMeasure (MindState (Fin N) n (Fin p) (Fin q))

namespace Learner

/-- EQUATIONS' admission, an interface of three distinct sensed contents. -/
def Admitted (L : Learner) : Prop :=
  InstanceAdmission L.inst ∧ Function.Injective L.iface ∧ ∀ k, L.iface k ∈ L.inst.sensed

/-- Every relation starts at zero almost surely. -/
def ZeroLinks (L : Learner) : Prop :=
  ∀ᵐ s ∂(L.prep : Measure (MindState (Fin L.N) L.n (Fin L.p) (Fin L.q))), ∀ i j, s (.inl (i, j)) = 0

/-- The entire state starts at zero. -/
def Blank (L : Learner) : Prop :=
  (L.prep : Measure (MindState (Fin L.N) L.n (Fin L.p) (Fin L.q))) = Measure.dirac 0

end Learner

/-- The query commands `{0} ∪ {2⁻ʲ : j ≥ 1}`. -/
def queryCommand : Option ℕ → ℝ := fun o ↦ o.elim 0 fun j ↦ (2 : ℝ)⁻¹ ^ (j + 1)

/-- The learner realizes a countable-instrument point. -/
def Learner.RealizesCt (L : Learner) (loads : Set ℝ≥0)
    (Q : CountableInstrument (Option ℕ × loads) JudgmentRecord) : Prop :=
  ∀ k, Nonempty (PointRealization L.inst L.iface (L.prep : Measure _) (queryCommand k.1)
    (k.2 : ℝ) (Q k : Measure JudgmentRecord))

/-- The learner realizes a randomized-instrument point. -/
def Learner.RealizesJt (L : Learner) (loads : Set ℝ≥0) (cmd : ProbabilityMeasure unitInterval)
    (Q : JointInstrument loads (V := JudgmentRecord) cmd) : Prop :=
  ∀ k : loads, Nonempty (JointRealization L.inst L.iface (L.prep : Measure _) (cmd : Measure _)
    ((k : ℝ≥0) : ℝ) ((Q k).1 : Measure (unitInterval × JudgmentRecord)))

/-- **The full native image on the countable instrument**, with a restriction on the learner. -/
def imageCt (loads : Set ℝ≥0) (R : Learner → Prop) :
    Set (CountableInstrument (Option ℕ × loads) JudgmentRecord) :=
  {Q | ∃ L : Learner, L.Admitted ∧ R L ∧ L.RealizesCt loads Q}

/-- **The full native image on the randomized instrument**, with a restriction on the learner. -/
def imageJt (loads : Set ℝ≥0) (cmd : ProbabilityMeasure unitInterval) (R : Learner → Prop) :
    Set (JointInstrument loads (V := JudgmentRecord) cmd) :=
  {Q | ∃ L : Learner, L.Admitted ∧ R L ∧ L.RealizesJt loads cmd Q}

end
end MindFormal.A961NativeCoding
