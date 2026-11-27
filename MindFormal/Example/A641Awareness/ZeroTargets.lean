import MindFormal.Example.UnconfinedLearning.Construction
import MindFormal.Example.PageReductions.NativeBitFamily
import MindFormal.Run.ActualScalarPaths

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ZeroTargets
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
abbrev Coord := UnconfinedLearning.Coord

/-- A native family with nonconstant gain, two unequal-rate III elements,
live focus and action-dependent primary input. Its bounded transform kills
targets even while every writer, trace and returned act continues. -/
structure Parameters where
  noise : ℝ
  rate : ℝ
  horizon : ℝ
  trace : ℝ
  noise_pos : 0<noise
  rate_pos : 0<rate
  horizon_pos : 0<horizon
  trace_pos : 0<trace
  awareness : ℝ≥0 := 0

def mind (P : Parameters) : EquationInstance 1 2 Unit Unit Coord :=
  { UnconfinedLearning.mind P.noise with
    activity := ⟨P.rate,2,1/2,P.rate_pos,by norm_num,by norm_num,by norm_num⟩
    transform := PageReductions.NativeBit.boundedTransform
    reads := { UnconfinedLearning.reads with awarenessBar := P.awareness }
    τ := fun _ ↦ P.horizon
    rate := fun _ ↦ P.trace }

theorem admission (P : Parameters) : InstanceAdmission (mind P) := by
  let h := UnconfinedLearning.admission P.noise P.noise_pos
  refine { h with
    awareness_nonnegative := P.awareness.coe_nonneg
    horizon_positive := fun _ ↦ P.horizon_pos
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ P.trace_pos
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    regular := { h.regular with
      transform := PageReductions.NativeBit.transform_lipschitz.locallyLipschitz }
    transform_bounded_lipschitz := admitted_lipschitz_on_balls
      PageReductions.NativeBit.transform_lipschitz _
    transform_growth := ?_ }
  refine ⟨1,by norm_num,fun z _ ↦ ?_⟩
  have hb := Saturation.ratio_bounds (le_max_right z 0)
  change |Saturation.ratio (max z 0)|≤1*(1+|z|)
  rw [abs_of_nonneg hb.1]
  linarith [abs_nonneg z]

theorem target_zero (P : Parameters) (u q : Fin 1 → ℝ)
    (z : MindState (Fin 1) 2 Unit Unit) (i : Fin 1) :
    normalizedTarget (mind P).activity.σ (mind P).activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) u q z) i=0 := by
  let J := assembledInputs (canonicalPresenceData (mind P).drift) u q z
  have hJ (j : Fin 1) : 0≤J j ∧ J j<1 := Saturation.ratio_bounds (le_max_right _ _)
  have hp : 2≤pool 2 J := by
    dsimp [pool]
    linarith [Finset.sum_nonneg (fun j (_ : j∈Finset.univ) ↦ (hJ j).1)]
  have hh : J i/pool 2 J≤1/2 := by
    apply (div_le_iff₀ (by linarith : 0<pool 2 J)).mpr
    linarith [(hJ i).2]
  exact max_eq_right (by change J i/pool 2 J-1/2≤0;linarith)

def start (x : ℝ≥0) (v : Fin 2 → ℝ) : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inl _) => x
    | .inr (.inr (.inl (_,b,_))) => v b
    | _ => 0,
   ⟨fun _ ↦ x.coe_nonneg,fun _ _ ↦ le_rfl⟩⟩

def constantNoise (P : Parameters) : ConstantInstanceNoise (mind P) :=
  ⟨(mind P).amplitude (0,0,0),fun _ ↦ rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def world (P : Parameters) (G : EquationGround Ω Coord) : ConstructedWorld (mind P) G :=
  let W := UnconfinedLearning.world P.noise P.noise_pos G
  { world := W.world
    causal := W.causal
    nonnegative := W.nonnegative
    off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i)) }

def data (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (x : ℝ≥0) (v : Fin 2 → ℝ) : ConstantAmplitudeData Ω 1 2 Unit Unit Coord :=
  admittedConstantData (mind P) (admission P) (constantNoise P) G hG (world P G)
    ⟨fun _ ↦ start x v,measurable_const⟩

def global (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (x : ℝ≥0) (v : Fin 2 → ℝ) (ω : Ω) : PhysicalGlobalData 1 2 Unit Unit :=
  (data P G hG x v).toPhysicalNoiseData.globalData ω

theorem global_start (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) (ω : Ω) :
    (global P G hG x v ω).state 0=(start x v).val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem actual_target_zero (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ)
    (ω : Ω) (t : ℝ) (i : Fin 1) :
    normalizedTarget (mind P).activity.σ (mind P).activity.g
      (assembledInputs (global P G hG x v ω).data
        ((global P G hG x v ω).input t) ((global P G hG x v ω).pulse t)
        ((global P G hG x v ω).state t)) i=0 := target_zero P _ _ _ i

theorem scalar_identity (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ)
    (ω : Ω) (H : ℝ≥0) (i : Fin 1) :
    actualScalarPath (data P G hG x v).toPhysicalNoiseData H i ω=
      actualScalarOU (data P G hG x v).toPhysicalNoiseData H i 0 ω := by
  ext t
  have hb (s : HorizonTime (H:ℝ)) :
      ((global P G hG x v ω).toFinite H).scalarTarget
        ((global P G hG x v ω).toFinite H).coupledHistory i s=0 := by
    have hz := actual_target_zero P G hG x v ω s i
    rw [physicalGlobal_input_eq _ H s s.2,physicalGlobal_state_eq _ H s s.2] at hz
    have hp := funext (physicalGlobal_pulse_eq (global P G hG x v ω) H s s.2)
    rw [hp] at hz
    exact hz
  have hc := actualScalar_comparison (data P G hG x v).toPhysicalNoiseData H i ω t
    (lo:=0) (hi:=0) (fun s _ ↦ by
      change 0≤((global P G hG x v ω).toFinite H).scalarTarget
        ((global P G hG x v ω).toFinite H).coupledHistory i s ∧
        ((global P G hG x v ω).toFinite H).scalarTarget
          ((global P G hG x v ω).toFinite H).coupledHistory i s≤0
      rw [hb s]
      exact ⟨le_rfl,le_rfl⟩)
  exact le_antisymm hc.2 hc.1

theorem ae_fields (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) :
    ∀ᵐ ω ∂G.μ,
      (∀ t,(global P G hG x v ω).driver t=
        ((constantNoise P).noise G).driver.path t ω) ∧
      (∀ t h,(global P G hG x v ω).read t h=UnconfinedLearning.bitWorld t h ω) := by
  filter_upwards [physicalBrownian_global_identification
    (data P G hG x v).toPhysicalNoiseData] with ω hω
  refine ⟨hω.1,fun t h ↦ (hω.2.1 t h).trans ?_⟩
  exact congrFun (congrFun (congrFun
    (UnconfinedLearning.world_eq P.noise P.noise_pos G) t) h) ω

theorem driver_activity (P : Parameters) (G : EquationGround Ω Coord)
    (t : ℝ≥0) (ω : Ω) :
    ((constantNoise P).noise G).driver.path t ω (.inr (.inl 0))=
      P.noise*G.brownian (.inr (.inl 0)) t ω := by
  simp [ConstantNoise.driver,constantLoading,ConstantInstanceNoise.noise,
    constantNoise,mind,UnconfinedLearning.mind]

end
end MindFormal.A641Awareness.ZeroTargets
