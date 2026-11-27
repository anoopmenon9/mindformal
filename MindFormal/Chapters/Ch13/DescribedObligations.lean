import MindFormal.Chapters.Ch13.DescribedPopulation
import MindFormal.Chapters.Ch13.DescribedCash
import MindFormal.Chapters.Ch13.DescribedInstrument
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! Unproved L47 conclusions in the complete source P/E contexts of L47.md.
These propositions assert no theorem and are never hypotheses of a tagged
proof. All paths and records below belong to the original StateExperiment.
External decoding is a plain function of those records, not a new interface. -/
namespace L47Open
noncomputable section
open MindFormal Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The second query starts at its actual native release, with the state,
clocks, writes and returned input left by the first answer. -/
def paired_choices (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (H1 H2 : ℝ) (first second : Fin N) (q1 q2 : ℝ) : Prop :=
  1 - q1 - q2 ≤ E.ground.μ.real {ω | ∃ t1 ∈ Icc (0 : ℝ) H1,
    ∃ t2 ∈ Icc (((E.supportHistory ω).native endTime false).release 1)
      (((E.supportHistory ω).native endTime false).release 1 + H2),
    E.supportRecord endTime false 0 ω = (t1, Sum.inl first) ∧
      E.supportRecord endTime false 1 ω = (t2, Sum.inl second)}

def goal_16_13_1 (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (H1 H2 : ℝ) (sure reducedRisk : Fin N) (q1 q2 : ℝ) : Prop :=
  paired_choices E endTime H1 H2 sure reducedRisk q1 q2

def goal_16_13_3 (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (H1 H2 : ℝ) (sure reducedRisk : Fin N) (q1 q2 : ℝ) : Prop :=
  paired_choices E endTime H1 H2 sure reducedRisk q1 q2

def goal_16_16_1 {M : ℕ} (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (Hchoice : ℝ) (highProbability : Fin N) (slot : Fin M → ℕ)
    (decodeP decodeDollar : (Fin M → Fin N ⊕ Unit) → ℝ ⊕ Unit)
    (amountMap : ℝ → ℝ) (readP readDollar Ep qchoice qretain qreport : ℝ) : Prop :=
  1 - qchoice - qretain - qreport ≤ E.ground.μ.real {ω |
    (∃ t ∈ Icc (0 : ℝ) Hchoice,
      E.supportRecord endTime false 0 ω = (t, Sum.inl highProbability)) ∧
    ∃ pP pDollar,
      decodeP (fun j ↦ (E.supportRecord endTime false (slot j) ω).2) = Sum.inl pP ∧
      decodeDollar (fun j ↦ (E.supportRecord endTime false (slot j) ω).2) = Sum.inl pDollar ∧
      amountMap readDollar - amountMap readP - 2 * Ep ≤ pDollar - pP ∧ pP < pDollar}

def goal_16_20_1 (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (H1 H2 : ℝ) (red blackOrYellow : Fin N) (q1 q2 : ℝ) : Prop :=
  paired_choices E endTime H1 H2 red blackOrYellow q1 q2

def goal_16_20_2 (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (H1 H2 : ℝ) (red blackOrYellow : Fin N) (q1 q2 : ℝ) : Prop :=
  paired_choices E endTime H1 H2 red blackOrYellow q1 q2

def goal_16_20_4 (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (H1 H2 : ℝ) (black redOrYellow : Fin N) (q1 q2 : ℝ) : Prop :=
  paired_choices E endTime H1 H2 black redOrYellow q1 q2

/-- The proof's comparative-reference versus owned-cash intervention, with
the same gain/loss functions and fragmentation charges in the source context.
The pair needs certified runs, rather than a shape forcing all native paths. -/
def goal_16_20_5 (endTime : ℝ≥0) (H1 H2 : ℝ) (known ambiguous : Fin 2 → Fin N)
    (q1 q2 : Bool → ℝ) : Prop :=
  ∃ E : Bool → StateExperiment Ω N n T Λ J,
    (E false).mind = (E true).mind ∧
    (E false).ground.μ = (E true).ground.μ ∧
    paired_choices (E false) endTime H1 H2 (known 0) (known 1) (q1 false) (q2 false) ∧
    paired_choices (E true) endTime H1 H2 (ambiguous 0) (ambiguous 1) (q1 true) (q2 true)

def goal_16_20_6 (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (H1 H2 : ℝ) (winner : Fin 2 → Fin N) (q1 q2 : ℝ) : Prop :=
  paired_choices E endTime H1 H2 (winner 0) (winner 1) q1 q2

/-- The actual finite catalogue and carried-state grid, not a continuous
or noiseless price. Cell indices are loss/gain and unlikely/likely. -/
def goal_16_19_1 {M : ℕ} (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (slot : Fin M → ℕ)
    (decode : Bool → Bool → (Fin M → Fin N ⊕ Unit) → ℝ ⊕ Unit)
    (mean : Bool → Bool → ℝ) (error : Fin M → ℝ) (instrumentError : ℝ) : Prop :=
  1 - (∑ j, error j) - instrumentError ≤ E.ground.μ.real {ω | ∀ loss rare,
    ∃ ce, decode loss rare (fun j ↦ (E.supportRecord endTime false (slot j) ω).2) = Sum.inl ce ∧
      (if loss then (if rare then (-1 : ℝ) else 1) else (if rare then 1 else -1)) *
        (ce - (if loss then -mean loss rare else mean loss rare)) > 0}

def goal_16_19_4 {M K : ℕ} (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (slot : Fin M → ℕ) (decode : Fin K → (Fin M → Fin N ⊕ Unit) → ℝ ⊕ Unit)
    (point : Fin K → Bool) (root priceError lo hi gridError : Fin K → ℝ)
    (queryError : Fin M → ℝ) (instrumentError : ℝ) : Prop :=
  1 - (∑ j, queryError j) - instrumentError ≤ E.ground.μ.real {ω | ∀ k,
    ∃ ce, decode k (fun j ↦ (E.supportRecord endTime false (slot j) ω).2) = Sum.inl ce ∧
      (if point k then |ce - root k| ≤ priceError k
       else ce ∈ Icc (lo k - gridError k) (hi k + gridError k))}

def goal_16_19_6 {M : ℕ} (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (slot : Fin M → ℕ) (decode : (Fin M → Fin N ⊕ Unit) → ℝ ⊕ Unit)
    (sign magnitude reportError retainError mapModulus qreport qretain : ℝ) : Prop :=
  1 - qreport - qretain ≤ E.ground.μ.real {ω | ∃ ce,
    decode (fun j ↦ (E.supportRecord endTime false (slot j) ω).2) = Sum.inl ce ∧
      |ce - sign * magnitude| ≤ reportError + mapModulus * retainError}

/-- Exactly FF1.5's two support calibrations. The source context fixes
the same learned value requirements at 1/10 and 3/25 and leaves every other
pool contributor inside its 41/100 residual, rather than deleting it. -/
def goal_16_19_7 (endTime : ℝ≥0) (horizon : ℝ) (port : Fin 2 ↪o Fin N)
    (root mean q0 q1 : ℝ) : Prop :=
  ∃ E : Bool → StateExperiment Ω N n T Λ J,
    (E false).mind = (E true).mind ∧ root > mean ∧
    (∀ frame ω,
      let G := (E frame).supportHistory ω
      let z := assembledInputs (E frame).mind.drift (G.input 0) (G.pulse 0) (G.state 0)
      normalizedTarget (E frame).mind.activity.σ (E frame).mind.activity.g z (port 0) =
        (if frame then 3 / 20 else 1 / 5) ∧
      normalizedTarget (E frame).mind.activity.σ (E frame).mind.activity.g z (port 1) =
        (if frame then 6 / 25 else 1 / 5) ∧
      (E frame).mind.reads.actionBar - physicalReadReal (E frame).mind.reads.output 0
        (mindValue (G.state 0) (port 0)) = 1 / 10 ∧
      (E frame).mind.reads.actionBar - physicalReadReal (E frame).mind.reads.output 0
        (mindValue (G.state 0) (port 1)) = 3 / 25) ∧
    1 - q0 ≤ (E false).ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) horizon,
      (E false).supportRecord endTime false 0 ω = (t, Sum.inl (port 0))} ∧
    1 - q1 ≤ (E true).ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) horizon,
      (E true).supportRecord endTime false 0 ω = (t, Sum.inl (port 1))}

def goal_16_19_8 {M : ℕ} (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (slot : Fin M → ℕ) (decode : (Fin M → Fin N ⊕ Unit) → ℝ ⊕ Unit)
    (mean : ℝ) (meanQuery : ℕ) (prospect : Fin N) (totalFailure : ℝ) : Prop :=
  1 - totalFailure ≤ E.ground.μ.real {ω | ∃ ce,
    decode (fun j ↦ (E.supportRecord endTime false (slot j) ω).2) = Sum.inl ce ∧
      (mean < ce ↔ (E.supportRecord endTime false meanQuery ω).2 = Sum.inl prospect)}

end
end L47Open
