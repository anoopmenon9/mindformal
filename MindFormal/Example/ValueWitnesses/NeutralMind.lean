import MindFormal.Example.ValueWitnesses.NeutralDrive
import MindFormal.Example.LearningReferenceBuilder
import MindFormal.Run.ChapterBundles

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Primitive construction of VH1.6's complete mind and its two activity
preparations. No contrast, Taylor coefficient or eventual bank is assigned. -/
namespace MindFormal.ValueWitnesses.NeutralFocus
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 2) 1 Unit Unit

def data : RationalMind 2 1 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 100
  g := 1/10
  β := 9999/10000
  η := fun _ ↦ 1/10000
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 100
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1/200
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ false
  awarenessBar := 0
  attentionBar := 0
  actionBar := 1
  pause := fun _ ↦ 3
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by decide +kernel

/-- Exactly the source drive and capped C1 presence replace the rational
builder's linear primitives. Both II terms and III remain complete. -/
def mind (eps : ℝ) : EquationInstance 2 1 Unit Unit Coord :=
  { data.toInstance data_admissible eps with
    drive := NeutralFocus.drive
    presence := NeutralFocus.presence }

theorem regular (eps : ℝ) : PresenceIndependentRegularity (mind eps).drift := by
  let A := data.admission data_admissible (by norm_num : (0:ℝ) < 1)
  exact { A.regular with
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_local q) _
    presence := fun R hR ↦ ⟨5,presence_lipschitz.mono (fun _ h ↦ h.1)⟩
    drive_growth := drive_growth }

/-- Admission is derived for every positive constant independent loading.
The source holds gain at one; no noisy infinite-limit claim follows. -/
theorem admitted {eps : ℝ} (heps : 0 < eps) : InstanceAdmission (mind eps) := by
  let A := data.admission data_admissible heps
  refine { A with
    regular := regular eps
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_joint_local _
    presence_differentiable := fun r _ ↦ (presence_deriv r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := presence_derivative_regular
    presence_growth := presence_growth
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono q v
    drive_attended := fun u _ v ↦ drive_focus u v
    drive_magnitude_monotone := fun u hu q _ v w hvw ↦ drive_magnitude u q hu v w hvw
    drive_magnitude_bounded := ?_
    drive_zero := drive_zero
    presence_nonnegative := presence_order.1
    presence_monotone := presence_order.2.1
    presence_zero := presence_order.2.2 }
  intro u hu q hq v b t
  have hb (w : Values) : |(mind eps).drive u q w| ≤ u+101 := by
    change |drive u q w| ≤ u+101
    have h := drive_bounds hu hq w
    rw [abs_of_nonneg (hu.trans h.1)]
    exact h.2
  exact ⟨u+101,fun _ ↦ hb _⟩

def constant (eps : ℝ) : ConstantInstanceNoise (mind eps) where
  matrix := fun c j ↦ eps*(data.loading c j : ℝ)
  constant := fun _ ↦ rfl

/-- The neutral start and the small history pair differ only in activity. -/
def initial (winner : Fin 2) (a : ℝ≥0) : PhysicalState 2 1 Unit Unit :=
  ⟨Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ if i = winner then a else 0)
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))), by
      constructor <;> intros <;> simp only [mindActivity, mindTrace, Sum.elim_inr,
        Sum.elim_inl] <;> positivity⟩

theorem initial_values (winner : Fin 2) (a : ℝ≥0) :
    (∀ i b t, mindValue (initial winner a).val i b t = 0) ∧
    (∀ i l, mindTrace (initial winner a).val i l = 0) ∧
    (∀ i j, mindRelation (initial winner a).val i j = 0) := by
  refine ⟨fun _ _ _ ↦ rfl,fun _ _ ↦ rfl,?_⟩
  intro i j
  simp [mindRelation,initial]

def input : C(ℝ, Fin 2 → ℝ) := ⟨fun _ _ ↦ 100, continuous_const⟩

def reference (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (H : ℝ≥0) :
    LearningReference (mind eps).drift H :=
  learningReferenceFromInput (mind eps).drift
    (canonicalPresence_regular_of_primitives _ (regular eps) presence_derivative_regular)
    (fun _ ↦ by norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]) H input
    (fun _ _ _ ↦ by norm_num [input]) (initial winner a)

/-- This auxiliary reference has prescribed mode zero. NeutralNative
constructs the reference whose focus mode comes from IV itself. -/
theorem reference_initial (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (H : ℝ≥0) :
    (reference eps winner a H).path ⟨0, le_rfl,H.coe_nonneg⟩ = (initial winner a).val :=
  learningReference_initial _

end
end MindFormal.ValueWitnesses.NeutralFocus
