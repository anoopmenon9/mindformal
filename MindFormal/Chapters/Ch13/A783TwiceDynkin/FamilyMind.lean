import MindFormal.Equations.RationalMind
import MindFormal.Run.A630TwoRaces.Prepared
import MindFormal.Run.A674GeneralNoise.Continuation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! **15.7's admitted reflected counterexample family, and its native runs.** Two contents: the
receiver `0` on a nonprimary sensed channel and one additional primary content `1`, live on its
port with delivery of its (zero) input, sharing the pool. `D(u, q, v) = u + q`, `ψ = [·]₊`, zero
residue, `c(r) = r`, scalar identity response, constant gain `M = 1`, rates `ν = σ = λ = η = 1`,
horizon one, `g = β = 1/2`; focus and action reads constant zero below the positive bars;
constant independent noise of size `e > 0` on every activity, relation and value coordinate,
none on the traces. The entering state has positive activities `1/2`, traces `1/2` and values
`1`, a zero receiver row and the primary content's self-weight `-1`. The world gives the receiver
a constant input and the primary content none, whatever the acts. -/

namespace MindFormal.A783TwiceDynkin.Family
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

/-- The coordinates of the family's mind, which also index its original sources. -/
abbrev Coord := CoordinateIndex (Fin 2) 1 Unit Unit
/-- A full state of the family's mind. -/
abbrev State := MindState (Fin 2) 1 Unit Unit

/-- The rational constants and functions of the family. -/
def data : RationalMind 2 1 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 2
  β := 1 / 2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ i ↦ if i = 1 then 1 else 0
  response := fun b b' ↦ if b = b' then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := {1}
  attentionActivity := 0
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 1
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c j ↦ if c = j then
    (match c with | .inr (.inr (.inr _)) => 0 | _ => 1) else 0
  start := fun _ ↦ 0
  schedule := [⟨1, fun _ ↦ [0], fun _ ↦ 0⟩]

theorem data_admissible : data.Admissible := by decide +kernel

/-- The family's mind with noise of size `e`. -/
def mind (e : ℝ) : EquationInstance 2 1 Unit Unit Coord := data.toInstance data_admissible e

/-- The family's constant noise. -/
def noise (e : ℝ) : ConstantInstanceNoise (mind e) :=
  ⟨fun c j ↦ e * (data.loading c j : ℝ), fun _ ↦ rfl⟩

/-- The entering state: activities `1/2`, values `1`, traces `1/2`, a zero receiver row and the
primary content's self-weight `-1`. -/
def start : State := fun c ↦
  match c with
  | .inl ij => if ij = (1, 1) then -1 else 0
  | .inr (.inl _) => 1 / 2
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 1 / 2

theorem start_physical : PhysicalMindState start :=
  ⟨fun i ↦ by change (0 : ℝ) ≤ 1 / 2; norm_num, fun i l ↦ by change (0 : ℝ) ≤ 1 / 2; norm_num⟩

/-- The input of an arm: `u` to the receiver, none to the primary content. -/
def armInput (u : ℝ) : Fin 2 → ℝ := ![u, 0]

theorem armInput_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ armInput u := fun i ↦ by
  fin_cases i <;> simp [armInput, hu]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- The constant world of an arm, which ignores every act. -/
def world (e : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    PrimitiveWorld μ ℱ (fun _ : Unit ↦ (mind e).sensed) where
  emit _ _ _ _ := armInput u
  joint := measurable_const
  progressive _ := measurable_const
  common_bound := .of_forall fun _ _ _ ↦
    ⟨‖armInput u‖, norm_nonneg _, fun _ _ ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun _ ↦ le_rfl⟩
  nonnegative _ _ _ _ := armInput_nonneg hu
  off_sensed _ _ _ _ i hi := absurd (Finset.mem_univ i) hi

/-- The family's member in an arm, as a primitive native group. -/
def group {e : ℝ} (he : 0 < e) {u : ℝ} (hu : 0 ≤ u) :
    PrimitiveGroup μ ℱ Unit (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ Unit) (fun _ ↦ Unit) Coord where
  member _ := mind e
  admission _ := hsAdmissionOfConstant (data.admission data_admissible he) (noise e)
  start _ _ := start
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ start_physical
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world e hu

variable [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The arm's native continuation on the ground's own sources. -/
def continuation {e : ℝ} (he : 0 < e) {u : ℝ} (hu : 0 ≤ u) :
    PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) he hu) hB :=
  Classical.choice ((group he hu).exists_native_continuation hB hnull)

def regulator {e : ℝ} (he : 0 < e) {u : ℝ} (hu : 0 ≤ u) :
    (continuation hB hnull he hu).Regulator :=
  Classical.choice ((continuation hB hnull he hu).exists_regulator hnull)

/-- **The arm's complete native experiment** from the entering state: every writer, value,
trace, the pool and both native clocks move; activity alone is reflected at zero. -/
def experiment {e : ℝ} (he : 0 < e) {u : ℝ} (hu : 0 ≤ u) :
    CompleteExperiment (A := Unit) (N := fun _ ↦ 2) (n := fun _ ↦ 1) (V := fun _ ↦ Unit)
      (Λ := fun _ ↦ Unit) hB :=
  A617Judgment.PreparedNative.complete (regulator hB hnull he hu) ⌈‖start‖⌉₊ ⌈‖armInput u‖⌉₊
    (fun _ ↦ rfl) (fun _ _ ↦ by
      change ‖armInput u‖ ≤ _
      exact_mod_cast Nat.le_ceil ‖armInput u‖)

variable {e : ℝ} (he : 0 < e) {u : ℝ} (hu : 0 ≤ u)

theorem experiment_member : (experiment hB hnull he hu).observed.member () = mind e := rfl

theorem experiment_emit (t : ℝ≥0) (h : (a : Unit) → FiniteActionHistory (Fin 2)) (ω : Ω) :
    (experiment hB hnull he hu).receipts.emit t h ω () = armInput u := rfl

theorem experiment_pulse (ω : Ω) (k : Fin 2) :
    (experiment hB hnull he hu).observed.pulseRemaining () ω k = 0 := rfl

theorem experiment_initial :
    ∀ᵐ ω ∂μ, (experiment hB hnull he hu).observed.path () 0 ω = start :=
  (continuation hB hnull he hu).initial.mono fun _ h ↦ h ()

theorem experiment_floor : A674GeneralNoise.FloorOnly (experiment hB hnull he hu) where
  activity _ _ := rfl
  upper _ _ := rfl
  links _ _ _ := rfl
  values _ _ _ _ := rfl

end
end MindFormal.A783TwiceDynkin.Family
