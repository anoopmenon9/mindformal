import MindFormal.Equations.RationalMind
import MindFormal.Run.CoholdingCertificate.Native
set_option linter.style.header false

/-! A finite-data instance of CT1's homogeneous positive constant-noise
corner. This file imports no chapter. All relation/value innovations remain
present; formation inputs and proposed seed paths are supplied separately. -/

namespace MindFormal.CoholdingExample
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
open AccessibleOutcome

abbrev Sources (N : ℕ) := Noisy N 1 Unit
abbrev State (N : ℕ) := MindState (Fin N) 1 Unit Unit

/-- CT1's finite positive gain, positive trace rate and activity time scale.
There is no acquired bank, quiet run or probability in the primitive data. -/
structure Parameters where
  ν : ℚ
  m : ℚ
  rate : ℚ
  ν_pos : 0 < ν
  m_pos : 0 < m
  rate_pos : 0 < rate

/-- Independent scalar loading, with only the deterministic trace row zero. -/
def rationalLoading {N : ℕ} : CoordinateIndex (Fin N) 1 Unit Unit → Sources N → ℚ
  | .inl ij, j => if j = .inl ij then 1 else 0
  | .inr (.inl i), j => if j = .inr (.inl i) then 1 else 0
  | .inr (.inr (.inl iba)), j => if j = .inr (.inr iba) then 1 else 0
  | .inr (.inr (.inr _)), _ => 0

/-- CT1's declared rational language, plain start, c=r, no residue,
no primary delivery, constant gain, identity response and native Y=O=x.
The source constants g, beta, sigma and alpha are retained exactly. -/
def rationalData (N : ℕ) (P : Parameters) : RationalMind N 1 Unit Unit (Sources N) where
  horizons := [()]
  rates := [()]
  ν := P.ν
  σ := 17 / 1000
  g := 1 / 10
  β := 9 / 10
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ P.rate
  driveInput := 1
  driveFocus := 1 / 8
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 0
  response := fun _ _ ↦ 1
  gainFloor := P.m
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := ∅
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1 / 50
  attentionBar := 2
  actionBar := 3
  pause := fun _ ↦ 1
  loading := rationalLoading
  start := fun _ ↦ 0
  schedule := [⟨1, fun _ ↦ [], fun _ ↦ 0⟩]

/-- Admission is proved from the finite primitive signs and the displayed
data. In particular C2 holds on every relation, activity and value row. -/
theorem rationalData_admissible (N : ℕ) (P : Parameters) :
    (rationalData N P).Admissible := by
  refine {
    horizons_nodup := by simp [rationalData]
    horizons_complete := fun t ↦ by cases t; simp [rationalData]
    rates_nodup := by simp [rationalData]
    rates_complete := fun l ↦ by cases l; simp [rationalData]
    ν_pos := P.ν_pos
    σ_pos := by norm_num [rationalData]
    g_pos := by norm_num [rationalData]
    g_lt_one := by norm_num [rationalData]
    β_pos := by norm_num [rationalData]
    β_lt_one := by norm_num [rationalData]
    value_dimension := le_rfl
    η_pos := fun _ ↦ by norm_num [rationalData]
    τ_pos := fun _ ↦ by norm_num [rationalData]
    τ_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_pos := fun _ ↦ P.rate_pos
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    driveInput_nonneg := by norm_num [rationalData]
    driveFocus_pos := by norm_num [rationalData]
    presence_nonneg := fun _ ↦ by norm_num [rationalData]
    delivery_nonneg := fun _ _ ↦ by norm_num [rationalData]
    gainFloor_pos := P.m_pos
    gainWeight_nonneg := fun _ _ ↦ by norm_num [rationalData]
    gainCap_nonneg := le_rfl
    primary_sensed := by simp [rationalData]
    attention_nonneg := by norm_num [rationalData]
    output_nonneg := by norm_num [rationalData]
    awareness_nonneg := by norm_num [rationalData]
    pause_pos := fun _ ↦ by norm_num [rationalData]
    activity_noise := fun i ↦ ⟨.inr (.inl i), by simp [rationalData, rationalLoading]⟩
    relation_noise := fun i j ↦ ⟨.inl (i, j), by simp [rationalData, rationalLoading]⟩
    value_noise := fun i t ↦ ⟨0, .inr (.inr (i, 0, t)), by
      simp [rationalData, rationalLoading]⟩
    trace_noise := fun _ _ _ ↦ rfl }

def mind (N : ℕ) (P : Parameters) (e : ℝ) : EquationInstance N 1 Unit Unit (Sources N) :=
  (rationalData N P).toInstance (rationalData_admissible N P) e

theorem admission (N : ℕ) (P : Parameters) {e : ℝ} (he : 0 < e) :
    InstanceAdmission (mind N P e) :=
  (rationalData N P).admission (rationalData_admissible N P) he

def constantNoise (N : ℕ) (P : Parameters) (e : ℝ) : ConstantInstanceNoise (mind N P e) :=
  ⟨fun c j ↦ e * (rationalLoading c j : ℝ), fun _ ↦ rfl⟩

def start (N : ℕ) : PhysicalState N 1 Unit Unit :=
  ⟨0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩

/-- Exact invertible loading on the original independent scalar basis. -/
def scalarLoading (N : ℕ) {e : ℝ} (he : 0 < e) :
    (Sources N → ℝ) ≃L[ℝ] (Sources N → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 e he.ne')

theorem scalarLoading_apply (N : ℕ) {e : ℝ} (he : 0 < e)
    (v : Sources N → ℝ) (j : Sources N) : scalarLoading N he v j = e * v j := by
  simp only [scalarLoading, ContinuousLinearEquiv.piCongrRight_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
  exact mul_comm _ _

theorem loading_eq (N : ℕ) (P : Parameters) {e : ℝ} (he : 0 < e)
    (v : Sources N → ℝ) (c : CoordinateIndex (Fin N) 1 Unit Unit) :
    (∑ j, (constantNoise N P e).matrix c j * v j) =
      fullLoading (Λ := Unit) (scalarLoading N he) v c := by
  rcases c with ij | (i | (iba | il)) <;>
    simp [constantNoise, rationalLoading, fullLoading, noisyInclusion,
      scalarLoading_apply, apply_ite, ite_mul]

/-- The actual canonical coefficients used by the physical constructor. -/
def coefficients (N : ℕ) (P : Parameters) (e : ℝ) : MindDriftData (Fin N) 1 Unit Unit :=
  canonicalPresenceData (mind N P e).drift

theorem coefficients_presence (N : ℕ) (P : Parameters) (e : ℝ) (r : Unit → ℝ) :
    (coefficients N P e).presence r = r () := by
  simp [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]

theorem coefficients_drive (N : ℕ) (P : Parameters) (e u q : ℝ)
    (v : Fin 1 → Unit → ℝ) :
    (coefficients N P e).drive u q v = u + q / 8 := by
  simp [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]
  ring

theorem coefficients_gain (N : ℕ) (P : Parameters) (e : ℝ)
    (v : Unit → Fin 1 → ℝ) : (coefficients N P e).gain v = (P.m : ℝ) := by
  simp [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]

theorem coefficients_reward (N : ℕ) (P : Parameters) (e : ℝ) (u : Fin N → ℝ)
    (b : Fin 1) : (coefficients N P e).reward u b = 0 := by
  simp [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]

theorem coefficients_response (N : ℕ) (P : Parameters) (e : ℝ)
    (z : Fin 1 → ℝ) (b : Fin 1) : (coefficients N P e).response z b = z 0 := by
  simp [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]

theorem coefficients_rate (N : ℕ) (P : Parameters) (e : ℝ) (l : Unit) :
    (coefficients N P e).rate l = (P.rate : ℝ) := rfl

theorem coefficients_beta (N : ℕ) (P : Parameters) (e : ℝ) :
    (coefficients N P e).β = (9 / 10 : ℝ) := by
  norm_num [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]

theorem coefficients_presenceDerivative (N : ℕ) (P : Parameters) (e : ℝ)
    (r : Unit → ℝ) (hr : 0 ≤ r) (l : Unit) :
    (coefficients N P e).presenceDerivative r l = 1 := by
  change canonicalPresenceGradient (mind N P e).presence r l = 1
  have h := (rationalData N P).presenceDerivative_eq
    (rationalData_admissible N P) r hr l
  change canonicalPresenceGradient (mind N P e).presence r l = _ at h
  simpa only [rationalData, Rat.cast_one] using h

theorem coefficients_transform (N : ℕ) (P : Parameters) (e z : ℝ) :
    (coefficients N P e).transform.ψ z = max z 0 := rfl

theorem coefficients_residue (N : ℕ) (P : Parameters) (e : ℝ) (r : Unit → ℝ) :
    (coefficients N P e).residue r = 0 := by
  simp [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]

theorem action_guard (N : ℕ) (P : Parameters) (e : ℝ)
    (z : PhysicalState N 1 Unit Unit) (i : Fin N) :
    (mind N P e).reads.guards false z i = mindActivity z.val i - 3 := by
  simp [mind, RationalMind.toInstance, rationalData, PhysicalNativeReads.guards,
    RationalMind.readMap, linearRead, physicalReadState]

theorem focus_guard (N : ℕ) (P : Parameters) (e : ℝ)
    (z : PhysicalState N 1 Unit Unit) (i : Fin N) :
    (mind N P e).reads.guards true z i =
      min (mindActivity z.val i - 1 / 50) (mindActivity z.val i - 2) := by
  norm_num [mind, RationalMind.toInstance, rationalData, PhysicalNativeReads.guards,
    RationalMind.readMap, linearRead, physicalReadState]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The constant physical formation display is a causal constructed world.
Every whole may be sensed for later return, while zero formation drive on
that port is an explicit choice of the input array, not a removed port. -/
def world (N : ℕ) (P : Parameters) (e : ℝ) (G : EquationGround Ω (Sources N))
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) : ConstructedWorld (mind N P e) G where
  world := fun _ _ _ ↦ U
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨‖U‖, norm_nonneg _, fun _ _ ↦ le_rfl⟩ }
  nonnegative := fun _ _ _ _ _ i ↦ hU i
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- All own-source/native assembly data come from the admitted rational
front end and original completed ground. No solution or preparation is input. -/
def setting (H : ℝ≥0) (N : ℕ) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) : ConstantSetting H Ω N 1 Unit Unit where
  mind := mind N P e
  admission := admission N P he
  noise := constantNoise N P e
  ground := G
  complete := hG
  world := world N P e G U hU
  start := start N
  input := fun _ ↦ U
  measurable_input := measurable_const
  inputBound := ‖U‖
  bound_nonneg := norm_nonneg _
  bounded_input := fun _ _ ↦ le_rfl
  nonnegative_input := fun _ _ i ↦ hU i
  empty_input := Filter.Eventually.of_forall fun _ _ _ ↦ rfl
  loading := scalarLoading N he
  loading_eq := loading_eq N P he

end
end MindFormal.CoholdingExample
