import MindFormal.Example.A699Shared.SupportPrimitives
import MindFormal.Run.ActualScalarPaths
import MindFormal.Tools.A699Shared.ScalarShortBound
import MindFormal.Tools.A699Shared.IntervalUpcross
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SameSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The fixed display ignores all action records, has no primary delivery,
and has a single bound before every possible native history. -/
def world (joint : Bool) (e : Scale) (G : EquationGround Ω Coord) :
    ConstructedWorld (mind joint e) G where
  world := fun _ _ _ ↦ 1
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨1, by norm_num, fun _ _ ↦ by change ‖(1 : Fin 2 → ℝ)‖ ≤ 1; simp⟩ }
  nonnegative := fun _ _ _ _ _ _ ↦ by change (0 : ℝ) ≤ 1; norm_num
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def data (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : ConstantAmplitudeData Ω 2 1 Unit Unit Coord :=
  admittedConstantData (mind joint e) (admission joint e) (noise joint e) G hG
    (world joint e G) ⟨fun _ ↦ start, measurable_const⟩

def global (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) : PhysicalGlobalData 2 1 Unit Unit :=
  (data joint e G hG).toPhysicalNoiseData.globalData ω

/-- This is existence of the actual complete run from primitive data.
Neither a prescribed state trajectory nor a successful event is supplied. -/
theorem complete_run (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (data joint e G hG).toPhysicalBrownianData.EvaluatedCompleteRun :=
  admitted_complete_run _ (admission joint e) _ G hG _ _

theorem global_start (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (global joint e G hG ω).state 0 = startValue :=
  physicalGlobal_state_zero _

theorem loading_formula (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (t : ℝ≥0) (ω : Ω) (c : Coord) :
    ((noise joint e).noise G).driver.path t ω c =
      match c with
      | .inr (.inr (.inr _)) => 0
      | _ => e.val * G.brownian (source joint c) t ω := by
  cases joint <;> rcases c with c | (c | (c | c)) <;>
    simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
      noise, PageReductions.Flat.matrix, flat, source]

theorem ae_fields (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, (global joint e G hG ω).driver t =
        ((noise joint e).noise G).driver.path t ω) ∧
      (∀ t h, (global joint e G hG ω).read t h = 1) := by
  filter_upwards [physicalBrownian_global_identification
    (data joint e G hG).toPhysicalNoiseData] with ω hω
  exact ⟨hω.1, hω.2.1⟩

def path (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (i : Fin 2) :
    Ω → C(HorizonTime (H : ℝ), ℝ) :=
  actualScalarPath (data joint e G hG).toPhysicalNoiseData H i

theorem path_measurable (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (i : Fin 2) :
    Measurable (path joint e G hG H i) := actualScalarPath_measurable _ H i

/-- The actual full-learning arrival event, including both endpoints. -/
def arrival (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (i : Fin 2) : Set Ω :=
  {ω | ∃ t : HorizonTime (H : ℝ), bar ≤ path joint e G hG H i ω t}

theorem arrival_measurable (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (i : Fin 2) :
    MeasurableSet (arrival joint e G hG H i) :=
  scalarHit_measurable (path_measurable joint e G hG H i) bar

theorem scalar_equation (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (i : Fin 2) :
    let D := (global joint e G hG ω).toFinite H
    ScalarDynamics H.coe_nonneg (path joint e G hG H i ω)
      (actualScalarDriver (data joint e G hG).toPhysicalNoiseData H i ω)
      (fun s ↦ D.scalarTarget D.coupledHistory i s -
        (path joint e G hG H i ω).IccExtend H.coe_nonneg s) := by
  intro D
  have h := physical_scalar_dynamics D D.coupledHistory i
  have he : path joint e G hG H i ω =
      pathCoordinate (D.response D.coupledHistory) (.inr (.inl i)) :=
    actualScalarPath_finite (data joint e G hG).toPhysicalNoiseData H i ω
  rw [← he] at h
  change ScalarDynamics _ _ _ (fun s ↦ (1 : ℝ) * (_ - _)) at h
  change ScalarDynamics _ _ (pathCoordinate D.driver (.inr (.inl i))) _
  simpa only [one_mul] using h

theorem target_bounds (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (i : Fin 2) (s : ℝ) :
    let D := (global joint e G hG ω).toFinite H
    0 ≤ D.scalarTarget D.coupledHistory i s ∧
      D.scalarTarget D.coupledHistory i s ≤ 1 := by
  intro D
  have h := assembledTarget_bounds D.data (D.world.input (D.coupledHistory false).val s)
    (historyPulse (D.pause true) (D.coupledHistory true).val s)
    ((D.response D.coupledHistory).IccExtend D.horizon_nonneg s) i
  refine ⟨h.1, h.2.le.trans ?_⟩
  exact sub_le_self _ D.data.activity.g_pos.le

end
end MindFormal.A699Shared.SameSupport
