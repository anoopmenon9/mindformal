import MindFormal.Example.ChoicePreparations.CycleFunctions
import MindFormal.Run.PhysicalGlobalPath

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set
open scoped NNReal BigOperators

abbrev Coord := CoordinateIndex (Fin 6) 2 Unit Unit

/-- 02.1's common directed cycle: A=0, B=1, C=2, P=3, N=4, Z=5. -/
def initialLink (i j : Fin 6) : ℚ :=
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=0) then -4
  else if (i=1 ∧ j=0) ∨ (i=2 ∧ j=1) ∨ (i=0 ∧ j=2) then -2 else 0

/-- The common completion/start, before its nonlinear drive is installed.
The 54 nontrace coordinates have distinct unit source rows. -/
def data : RationalMind 6 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 100
  σ := 1
  g := 1/10
  β := 99/100
  η := fun _ ↦ 1/1000000
  τ := fun _ ↦ 1
  rate := fun _ ↦ 10
  driveInput := 1
  driveFocus := 1/100
  residue := fun _ ↦ 1/1000
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if (b=0 ∧ i=3) ∨ (b=1 ∧ i=4) then 1 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1/100
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := {0,1,2,3,4}
  primary := {3,4}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b=0 then 1 else -1
  outputs := fun i ↦ decide (i<3)
  awarenessBar := 1/20
  attentionBar := 1/5
  actionBar := 3/10
  pause := fun _ ↦ 1/5
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then 1 else 0
  start := fun c ↦ match c with
    | .inl (i,j) => initialLink i j
    | _ => 0
  schedule := []

set_option maxRecDepth 10000 in
theorem data_admissible : data.Admissible := by decide +kernel

/-- The fixed loading in the shared completion, exactly 5·10⁻⁸. -/
def epsilon : ℝ := 1/20000000

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]

/-- All menus use this same admitted instance, including the full moving
value-dependent reception, both learning equations and native reads. -/
def mind : EquationInstance 6 2 Unit Unit Coord :=
  { data.toInstance data_admissible epsilon with drive := drive }

theorem regular : PresenceIndependentRegularity mind.drift := by
  let A := data.admission data_admissible epsilon_pos
  refine { A.regular with
    drive := fun q _ ↦ drive_branch_regular q
    drive_growth := ?_ }
  refine ⟨2, by norm_num, fun u hu q hq v ↦ ?_⟩
  have hb := drive_bounds (u := u) hq v
  change |drive u q v| ≤ 2 * (1 + u + ‖v‖)
  rw [abs_of_nonneg (hu.trans hb.1)]
  nlinarith [norm_nonneg v]

theorem admitted : InstanceAdmission mind := by
  let A := data.admission data_admissible epsilon_pos
  refine { A with
    regular := regular
    drive_bounded_lipschitz := drive_regular
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono q v
    drive_attended := fun u _ v ↦ drive_attended u v
    drive_magnitude_monotone := fun u _ q hq v w h ↦ drive_magnitude_mono hq v w h
    drive_magnitude_bounded := ?_
    drive_zero := drive_zero }
  intro u hu q hq v b t
  refine ⟨u+201/10000, fun r ↦ ?_⟩
  change |drive u q _| ≤ _
  exact abs_le.mpr ⟨le_trans (by linarith) (drive_bounds hq _).1, (drive_bounds hq _).2⟩

def constant : ConstantInstanceNoise mind :=
  ⟨fun c j ↦ epsilon * data.loading c j, fun _ ↦ rfl⟩

/-- No preparation/reset changes the shared start between menu arms. -/
def start : PhysicalState 6 2 Unit Unit :=
  ⟨fun c ↦ (data.start c : ℝ), by
    constructor <;> intros <;> norm_num [mindActivity, mindTrace, data]⟩

theorem start_arrays :
    (∀ i, mindActivity start.val i=0) ∧
    (∀ i, mindTrace start.val i ()=0) ∧
    (∀ i b, mindValue start.val i b ()=0) ∧
    (∀ i j, mindRelation start.val i j = (initialLink i j : ℝ)) := by
  constructor
  · intro i
    norm_num [start, mindActivity, data]
  constructor
  · intro i
    norm_num [start, mindTrace, data]
  constructor
  · intro i b
    norm_num [start, mindValue, data]
  · intro i j
    rfl

theorem reads (s : NativeReadState 2 Unit) :
    mind.reads.attention s = s.val.1 ∧
      mind.reads.output s = s.val.1 + s.val.2 0 () - s.val.2 1 () := by
  simp [mind, data, RationalMind.toInstance, RationalMind.readMap,
    linearRead_apply, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

end
end MindFormal.ChoicePreparations.Cycle
