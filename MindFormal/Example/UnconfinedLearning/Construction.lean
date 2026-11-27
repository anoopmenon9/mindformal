import MindFormal.Example.UnconfinedLearning.Admission
import MindFormal.Example.UnconfinedLearning.World
import MindFormal.Example.UnconfinedLearning.GlobalContrast
import MindFormal.Run.ConstantAdapter
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false

/-! The actual all-horizon physical native run of ST6/ST7/ST13. The only
supplied stochastic object is the completed independent Brownian ground. -/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def zeroStart : PhysicalState 1 2 Unit Unit := ⟨0, by
  constructor <;> intros <;> simp [mindActivity, mindTrace]⟩

def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) where
  matrix := (mind ε).amplitude (0,0,0)
  constant := fun _ ↦ rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every coefficient, world, start, read and pause is constructed from
the source and the probability ground. No solved run is a parameter. -/
def data (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : ConstantAmplitudeData Ω 1 2 Unit Unit Coord :=
  admittedConstantData (mind ε) (admission ε hε) (constantNoise ε) G hG
    (world ε hε G) ⟨fun _ ↦ zeroStart, measurable_const⟩

def global (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) : PhysicalGlobalData 1 2 Unit Unit :=
  (data ε hε G hG).toPhysicalNoiseData.globalData ω

/-- The source Brownian contrast, on the original ground. -/
def brownian (G : EquationGround Ω Coord) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt (5/4:ℝ))⁻¹ *
    (G.brownian (valueCoord 0) t ω-G.brownian (valueCoord 1) t ω/2)

theorem brownian_law (G : EquationGround Ω Coord) : IsBrownianReal (brownian G) G.μ := by
  let := G.probability
  exact contrast_brownian G.isBrownian G.joint_independent

/-- The normalized contrast's next increment is independent of every
real read known on the original entering filtration. -/
theorem brownian_fresh (G : EquationGround Ω Coord) (s t : ℝ≥0)
    (φ : Ω → ℝ) (hφ : Measurable[G.filtration s] φ) :
    IndepFun φ (fun ω ↦ brownian G (s+t) ω-brownian G s ω) G.μ := by
  have hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
  have hm : Measurable (fun z : Coord × ℝ≥0 → ℝ ↦
      (Real.sqrt (5/4:ℝ))⁻¹*(z (valueCoord 0,t)-z (valueCoord 1,t)/2)) :=
    ((measurable_pi_apply (valueCoord 0,t)).sub
      ((measurable_pi_apply (valueCoord 1,t)).div_const 2)).const_mul _
  have h := hB.indepFun_future hφ hm
  convert h using 1
  funext ω
  dsimp [brownian]
  ring

theorem global_drift (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (global ε hε G hG ω).data = (mind ε).drift := rfl

theorem global_zero (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (global ε hε G hG ω).state 0 = 0 := by
  rw [physicalGlobal_state_zero]
  rfl

/-- Every finite horizon reads precisely its strict prior actual V
prefix. This is proved by the builder's compatibility, not supplied. -/
theorem input_from_prefix (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hw : ∀ t h, (global ε hε G hG ω).read t h = bitWorld t h ω)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    (global ε hε G hG ω).input t = fun _ ↦
      bitRead (actionPast t (((global ε hε G hG ω).toFinite H).coupledHistory false).val) := by
  rw [physicalGlobal_input_eq _ H t ht]
  change (global ε hε G hG ω).read (max t 0)
    (actionPast (max t 0)
      (((global ε hε G hG ω).toFinite H).coupledHistory false).val) = _
  rw [max_eq_left ht.1, hw]
  rfl

theorem input_at_zero (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hw : ∀ t h, (global ε hε G hG ω).read t h = bitWorld t h ω) :
    (global ε hε G hG ω).input 0 = fun _ ↦ 1 := by
  rw [input_from_prefix ε hε G hG ω hw 0 0 ⟨le_rfl,le_rfl⟩,
    bitRead_at_zero _ (((global ε hε G hG ω).toFinite 0).coupledHistory false).property]

theorem driver_value (ε : ℝ) (G : EquationGround Ω Coord)
    (t : ℝ≥0) (ω : Ω) (b : Fin 2) :
    ((constantNoise ε).noise G).driver.path t ω (valueCoord b) =
      ε*G.brownian (valueCoord b) t ω := by
  simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
    constantNoise, mind, valueCoord]

theorem driver_contrast (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (t : ℝ≥0) (ω : Ω) :
    contrast ((data ε hε G hG).toPhysicalNoiseData.driver.path t ω) =
      ε*Real.sqrt (5/4:ℝ)*brownian G t ω := by
  change ((constantNoise ε).noise G).driver.path t ω (valueCoord 0)-
    ((constantNoise ε).noise G).driver.path t ω (valueCoord 1)/2 = _
  rw [driver_value, driver_value]
  have hs : Real.sqrt (5/4:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  dsimp [brownian]
  field_simp [hs]

/-- One common event gives the source contrast identity at every real
nonnegative time and the original bit read at every time/history. -/
theorem ae_global_identification (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t : ℝ, 0 ≤ t → contrast ((global ε hε G hG ω).state t) =
        ε*Real.sqrt (5/4:ℝ)*brownian G t.toNNReal ω) ∧
      (∀ t h, (global ε hε G hG ω).read t h = bitWorld t h ω) := by
  filter_upwards [physicalBrownian_global_identification
    (data ε hε G hG).toPhysicalNoiseData] with ω hω
  refine ⟨fun t ht ↦ ?_, ?_⟩
  swap
  · intro t h
    exact (hω.2.1 t h).trans (congrFun (congrFun (congrFun (world_eq ε hε G) t) h) ω)
  rw [global_contrast ε _ (global_drift ε hε G hG ω) t ht,
    global_zero, show contrast (0 : MindState (Fin 1) 2 Unit Unit)=0 from
      (by simp [contrast, mindValue]),
    zero_add]
  rw [show (global ε hε G hG ω).driver t.toNNReal =
    (data ε hε G hG).toPhysicalNoiseData.driver.path t.toNNReal ω from hω.1 _]
  exact driver_contrast ε hε G hG _ ω

end
end MindFormal.UnconfinedLearning
