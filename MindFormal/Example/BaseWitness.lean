import MindFormal.Example.BaseReference
import MindFormal.Run.FrozenRun
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.LearningRun
import MindFormal.Run.SearchData
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 02.12, base world: zero input at every time, realization and own
history. Joint measurability, history-progressiveness, common boundedness,
nonnegativity and sensed support are all proved, not postulated. -/
def baseWorld (G : EquationGround Ω (Fin 3)) : ConstructedWorld (baseInstance baseTime) G where
  world := fun _ _ _ ↦ 0
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall (fun _ _ _ _ _ ↦
      ⟨0,le_rfl,fun _ _ ↦ by simp [strictPastInput]⟩) }
  nonnegative := fun _ _ _ _ _ ↦ le_rfl
  off_sensed := fun _ _ _ _ _ _ _ ↦ rfl

/-- 02.12, base start: the deterministic zero physical state on the given
Brownian ground. Its F0-measurability is the constant-function theorem. -/
def baseStart (G : EquationGround Ω (Fin 3)) : EquationStart G 1 1 Unit Unit :=
  ⟨fun _ ↦ baseZero,measurable_const⟩

/-- 02.12, base witness run input THROUGH THE ADAPTER, not a manually
inhabited old bundle. The only supplied object is a Brownian probability ground
with completed F0; instance admission, constant noise, world and start are proved. -/
def baseData (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    ConstantAmplitudeData Ω 1 1 Unit Unit (Fin 3) :=
  admittedConstantData (baseInstance baseTime) (base_admission baseTime base_time_bounds.1)
    (baseConstantNoise baseTime) G hG (baseWorld G) (baseStart G)

/-- 02.12, base witness actual world: its constructed total input is
identically zero, including on exceptional realizations. Only the given
completed Brownian ground is a hypothesis; no solved-input identity is assumed. -/
theorem base_input_zero (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (z : Ω) (t : ℝ) : ((baseData G hG).toPhysicalBrownianData.globalData z).input t = 0 := by
  simp only [PhysicalGlobalData.input,PhysicalNoiseData.globalData]
  split_ifs <;> rfl

/-- 02.12, base witness IV: its actual native focus pulse vanishes.
The constant zero attention read and threshold one preclude all attained
events, independently of the noisy state. This proves a mode identity from
the native records, given only the completed Brownian ground. -/
theorem base_pulse_zero (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (z : Ω) (t : ℝ) : ((baseData G hG).toPhysicalBrownianData.globalData z).pulse t = 0 := by
  let D := (baseData G hG).toPhysicalBrownianData.globalData z
  have hn (k : ℕ) : ((D.native t true).search k).event = none := by
    cases he : ((D.native t true).search k).event with
    | none => rfl
    | some p =>
      have ha := ((D.native t true).search k).attained p.1 p.2 he |>.2.2
      change 0 ≤ min (mindActivity (D.realPath p.1).val p.2 - 1) (0-1) at ha
      have hb := (le_min_iff.mp ha).2
      norm_num at hb
  funext i
  change nativeFocusPulse (D.native t true) t i = 0
  simp [nativeFocusPulse,hn]

/-- 02.20, base witness source loading: every absolute matrix row sum
at unit excursion levels is bounded by the positive base time. Relation,
activity and value each attain this nonzero bound; the trace row is zero. -/
theorem base_rows (i : CoordinateIndex (Fin 1) 1 Unit Unit) :
    (∑ j : Fin 3, |baseMatrix baseTime i j| * (1 : ℝ)) ≤ baseTime := by
  rcases i with i | (i | (i | i)) <;>
    simp [baseMatrix,Fin.sum_univ_succ,abs_of_pos base_time_bounds.1,base_time_bounds.1.le]

/-- 02.20, base witness: its frozen corridor is supplied as a term with
every field verified. U=B=d0=Delta_u=epsilon_u=0, C=1, dw=H, Delta_q=H,
unit source levels and the whole probability space are explicit. The closure
uses the proved 1/50 bound, not an assumed solved-state corridor. -/
def baseFrozenControl (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    FrozenCorridorControl (baseData G hG).toPhysicalBrownianData baseFrozenReference where
  U := 0
  B := 0
  C := 1
  d0 := 0
  dw := baseTime
  Δu := 0
  Δq := baseTime
  εu := 0
  hU := le_rfl
  hB := le_rfl
  hC := by norm_num
  hd0 := le_rfl
  hdw := base_time_bounds.1.le
  hΔu := le_rfl
  hΔq := base_time_bounds.1.le
  levels := fun _ ↦ 1
  levels_pos := fun _ ↦ by norm_num
  rows := base_rows
  world := univ
  world_measurable := MeasurableSet.univ
  world_mass := by
    let inst : IsProbabilityMeasure G.μ := G.probability
    change 1-0 ≤ G.μ.real univ
    simp
  reference_bound := fun _ ↦ by simp [baseFrozenReference]
  reference_input := fun _ _ ↦ by simp [baseFrozenReference]
  start_bound := fun _ ↦ by change ‖(0 : MindState (Fin 1) 1 Unit Unit)-0‖ ≤ 0; simp
  input_bound := fun _ _ _ _ ↦ by rw [base_input_zero]; simp
  input_error := fun _ _ _ ↦ by simp [baseFrozenReference,base_input_zero]
  focus_error := fun _ _ _ ↦ by
    simpa [baseFrozenReference,base_pulse_zero] using base_time_bounds.1.le
  closure := by
    change frozenCorridorError baseDrift basePhysicalRegular
      baseTime 0 0 1 0 baseTime 0 baseTime < 1
    have h := base_time_bounds.2.2.1
    simp only [frozenCorridorError,zero_add,baseK,baseM] at *
    nlinarith

/-- 02.20, base witness: the continuing-reference control uses the SAME
admitted run, horizon and explicit budgets. Its complete reference equation
was verified in baseLearningReference, and closure follows from 1/50. -/
def baseLearningControl (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    LearningCorridorControl (baseData G hG).toPhysicalBrownianData
      (fun _ ↦ baseLearningReference) where
  U := 0
  B := 0
  C := 1
  d0 := 0
  dw := baseTime
  Δu := 0
  Δq := baseTime
  εu := 0
  hU := le_rfl
  hB := le_rfl
  hC := by norm_num
  hd0 := le_rfl
  hdw := base_time_bounds.1.le
  hΔu := le_rfl
  hΔq := base_time_bounds.1.le
  levels := fun _ ↦ 1
  levels_pos := fun _ ↦ by norm_num
  rows := base_rows
  world := univ
  world_measurable := MeasurableSet.univ
  world_mass := (baseFrozenControl G hG).world_mass
  reference_bound := fun _ _ ↦ by simp [baseLearningReference]
  reference_input := fun _ _ _ ↦ by simp [baseLearningReference]
  start_bound := (baseFrozenControl G hG).start_bound
  input_bound := (baseFrozenControl G hG).input_bound
  input_error := fun _ _ _ ↦ by simp [baseLearningReference,base_input_zero]
  focus_error := fun _ _ _ ↦ by
    simpa [baseLearningReference,base_pulse_zero] using base_time_bounds.1.le
  closure := by
    change learningCorridorError baseDrift basePhysicalRegular
      baseTime 0 0 1 0 baseTime 0 baseTime < 1
    have h := base_time_bounds.2.2.2
    simp only [learningCorridorError,zero_add,baseK] at *
    linarith

/-- 02.12/02.20: an inhabited LiveBodyData for the admitted base instance,
given only a completed Brownian ground. Reference and control are constructed. -/
def baseLive (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    LiveBodyData Ω 1 1 Unit Unit (Fin 3) :=
  ⟨⟨baseData G hG,G.probability,baseHorizon,baseFrozenReference,baseFrozenControl G hG,
    LocallyLipschitz.const _⟩,fun _ _ _ ↦ rfl⟩

/-- 02.12/02.20: an inhabited LearningRun for the SAME admitted base
instance, given only the completed Brownian ground. Nothing about a chapter
behavior, reference equation, preparation or control is hypothesized. -/
def baseLearningRun (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    LearningRun Ω 1 1 Unit Unit (Fin 3) (constantCase _ _ _) :=
  ⟨baseData G hG,G.probability,baseHorizon,fun _ ↦ baseLearningReference,
    baseLearningControl G hG,LocallyLipschitz.const _⟩

/-- 02.12/02.20, SE1 interface witness: LiveSearchData is inhabited for
the same admitted mind. Full normalized-target enclosure [0,3/4] is derived;
start zero and positive activity noise H are proved; its Brownian identity
comes from the explicit one-source activity row. Only the ground is given. -/
def baseSearch (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    LiveSearchData (Ω := Ω) (N := 1) (n := 1) (T := Unit) (Λ := Unit) (J := Fin 3)
      (𝒩 := constantCase _ _ _) where
  C := (baseLive G hG).toLiveData
  item := 0
  need := 1
  lo := 0
  hi := 1-(baseData G hG).data.activity.g
  start := 0
  sigma := baseTime
  enclosure := by
    let inst : IsProbabilityMeasure (baseData G hG).toPhysicalBrownianData.μ := G.probability
    exact corridor_scalar_universal_enclosure (baseFrozenControl G hG) 0 1
  horizon_pos := base_time_bounds.1
  lower_nonneg := le_rfl
  upper_nonneg := by change (0 : ℝ) ≤ 1-1/4; norm_num
  start_nonneg := le_rfl
  noise_pos := base_time_bounds.1
  initial := fun _ ↦ rfl
  brownian := G.brownian 1
  brownian_spec := G.isBrownian 1
  noise_identity := actualScalarDriver_single_source (baseData G hG).toPhysicalBrownianData
    baseHorizon 0 (1 : Fin 3) baseTime (by
      intro j
      simp [baseData,AmplitudeData.toPhysicalBrownianData,AmplitudeData.toPhysicalNoiseData,
        admittedConstantData,admittedData,ConstantInstanceNoise.noise,baseConstantNoise,baseMatrix])

/-- 02.12/02.20, base non-vacuity certificate: admission, all three
application bundles and their SAME adapter data coexist. The ONLY assumptions
are a given Brownian probability ground and its F0 completion. The two controls
and the search control have failure <=2/17<1; neither admission, reference,
control, numeric closure nor a failure bound is supplied as a premise. -/
theorem admitted_base_witness (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    InstanceAdmission (baseInstance baseTime) ∧
    (baseLive G hG).data = baseData G hG ∧ (baseLearningRun G hG).data = baseData G hG ∧
    (baseSearch G hG).C.data = baseData G hG ∧
    (baseLive G hG).control.failure ≤ 2/17 ∧
    (baseLearningRun G hG).control.failure ≤ 2/17 ∧
    (baseSearch G hG).C.control.failure ≤ 2/17 ∧ (2/17 : ℝ) < 1 := by
  have hf : (baseLive G hG).control.failure ≤ 2/17 := by
    change min 1 (0+sourceExcursionFailure baseHorizon (fun _ : Fin 3 ↦ 1)) ≤ 2/17
    simpa only [zero_add] using (min_le_right 1 _).trans base_source_failure
  exact ⟨base_admission baseTime base_time_bounds.1,rfl,rfl,rfl,hf,hf,hf,by norm_num⟩

end
end MindFormal
