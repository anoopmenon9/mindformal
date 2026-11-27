import MindFormal.Example.A641Practice.SymmetricFinite
import MindFormal.Run.A666Repairs.Priority
import MindFormal.Run.RetellingSeparation.GroundPermutation
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice
open A641Practice.Symmetric
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A physical D13 realization, including its admitted coefficients,
original Brownian basis, entering arrays, full path, regulator, input,
focus mode and both native calendars. Physical priority is explicit.
The two preparations below are distinct records of these physical data;
the same instrument reads their respective actual states and records. -/
structure NativeD13 (Ω : Type*) [MeasurableSpace Ω] where
  noise : ℝ
  positive : 0 < noise
  ground : EquationGround Ω Coord
  completed : CompletedEquationGround ground
  entering : PhysicalState 6 2 Unit Unit
  rank : Fin 6 ≃ Fin 6
  path : Ω → C(ℝ,PhysicalState 6 2 Unit Unit)
  input : Ω → ℝ → Fin 6 → ℝ
  driver : Ω → C(ℝ≥0,State)
  push : Ω → C(ℝ,Fin 6 → ℝ)
  mode : Ω → ℝ → Fin 6 → ℝ
  event : Ω → ℝ≥0 → Bool → ℕ → Option (ℝ × Fin 6)

namespace NativeD13
variable {Ω : Type*} [MeasurableSpace Ω]

def model (P : NativeD13 Ω) := mind P.noise
theorem admission (P : NativeD13 Ω) : InstanceAdmission P.model := admitted P.positive

def state (P : NativeD13 Ω) (ω : Ω) (t : ℝ) : State := (P.path ω t).val

def slot (P : NativeD13 Ω) (ω : Ω) (H : ℝ≥0) (c : Bool) (k : ℕ) : ActionSlot (Fin 6) :=
  observedSlot (P.event ω H c k)

def answered (P : NativeD13 Ω) (Q : Readiness.Instrument 6)
    (bar clearance : ℝ) (H : ℝ≥0) : Set Ω :=
  {ω | Readiness.answerRead (fun t i ↦ mindActivity (P.state ω t) i)
    (P.slot ω H false) Q bar clearance 0 H}

def understood (P : NativeD13 Ω) (Q : Readiness.Instrument 6)
    (bar clearance : ℝ) (H : ℝ≥0) : Set Ω :=
  {ω | Readiness.understandingRead (fun t i ↦ mindActivity (P.state ω t) i)
    Q bar clearance 0 H}

def baselineAt (P : NativeD13 Ω) (H : ℝ≥0) (ω : Ω) : BaselineRecordType :=
  ((fun t c ↦ P.state ω t c.val),(fun t i ↦ P.input ω t i.val),P.slot ω H false)

def baselineLaw (P : NativeD13 Ω) (H : ℝ≥0) : Measure BaselineRecordType :=
  Measure.map (P.baselineAt H) P.ground.μ

/-- Full equation and physical regulator, all native searches, all
unfinished focus pulses and original finite Brownian innovations. These
are verified outputs of the transport, not supplied successful events. -/
def Valid (P : NativeD13 Ω) (H : ℝ≥0) : Prop :=
  (∀ ω, P.state ω 0=P.entering.val) ∧
  (∀ ω t, 0 ≤ t → ∀ c,
    P.state ω t c=P.entering.val c+
      (∫ s in (0:ℝ)..t, assembledDrift P.model.drift
        (P.input ω s) (P.mode ω s) (P.state ω s) c)+P.driver ω t.toNNReal c+
      (match c with | .inr (.inl i) => P.push ω t i | _ => 0)) ∧
  (∀ ω i, P.push ω 0 i=0 ∧ ContinuousOn (fun t ↦ P.push ω t i) (Ici 0) ∧
    MonotoneOn (fun t ↦ P.push ω t i) (Ici 0) ∧
    ∀ a b, 0 ≤ a → a ≤ b →
      (∀ t∈Icc a b, 0 < mindActivity (P.state ω t) i) → P.push ω a i=P.push ω b i) ∧
  (∀ ω (K : ℝ≥0) c, ∃ S : PrioritySchedule P.rank
      (fun t i ↦ P.model.reads.guards c (P.path ω t) i)
      (fun t i ↦ P.model.reads.scores c (P.path ω t) i) (K:ℝ) (P.model.pause c),
      ∀ k, (S.search k).event=P.event ω K c k) ∧
  (∀ ω (K : ℝ≥0) t, t∈Icc (0:ℝ) (K:ℝ) → ∀ i,
    P.mode ω t i=if ∃ k s, P.event ω K true k=some (s,i) ∧
      s ≤ t ∧ t < s+P.model.pause true then 1 else 0) ∧
  (∀ᵐ ω ∂P.ground.μ, ∀ t ≤ H, ∀ c,
    P.driver ω t c=loadedSum (PageFamily.matrix P.noise c) P.ground.brownian t ω)

end NativeD13

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Construct both physical preparations by transporting all primitive
arrays and their solved native realization, including the priority order.
The original numerical solver is used as a solver, not as the physical
probe instrument. No winner, readiness event or pair is an input. -/
def nativePreparation (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (noise : ℝ) (hn : 0 < noise) (changed first : Bool) (H : ℝ≥0) : NativeD13 Ω where
  noise := noise
  positive := hn
  ground := RetellingSeparation.permutedGround B (Relabel.coordinate (encoding first))
  completed := RetellingSeparation.permutedGround_completed B hB _
  entering := ⟨semanticState first initial.val,Relabel.physical _ _ initial.property⟩
  rank := encoding first
  path := fun ω ↦ ⟨fun t ↦ ⟨semanticState first
    (((experiment B hB noise hn changed H).supportHistory ω).state t),
      Relabel.physical _ _ (((experiment B hB noise hn changed H).supportHistory ω).realPath t).property⟩,
      by apply Continuous.subtype_mk; apply continuous_pi; intro c;
         dsimp only [semanticState,Relabel.state]; fun_prop⟩
  input := fun ω t ↦ semanticInput first (((experiment B hB noise hn changed H).supportHistory ω).input t)
  driver := fun ω ↦ ⟨fun t ↦ semanticState first
      (((experiment B hB noise hn changed H).supportHistory ω).driver t),
      by apply continuous_pi; intro c; dsimp only [semanticState,Relabel.state]; fun_prop⟩
  push := fun ω ↦ ⟨fun t i ↦ ((experiment B hB noise hn changed H).supportHistory ω).realPush t
      (encoding first i),by apply continuous_pi; intro i; fun_prop⟩
  mode := fun ω t i ↦ ((experiment B hB noise hn changed H).supportHistory ω).pulse t (encoding first i)
  event := fun ω K c k ↦ semanticEvent first
    ((((experiment B hB noise hn changed H).supportHistory ω).native K c).search k).event

/-- The entering high and low implication preparations are physically
different at the same physical port 1; both keep cue/output/reward ports. -/
theorem preparations_distinct (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (noise : ℝ) (hn : 0 < noise) (changed : Bool) (H : ℝ≥0) :
    (nativePreparation B hB noise hn changed true H).entering ≠
      (nativePreparation B hB noise hn changed false H).entering := by
  intro he
  have hh := congrArg (fun X : PhysicalState 6 2 Unit Unit ↦ mindActivity X.val 1) he
  norm_num [nativePreparation,semanticState,encoding,Relabel.state,Relabel.coordinate,
    initial,mindActivity,exchange,Equiv.swap_apply_def] at hh

end
end MindFormal.A666Repairs
