import MindFormal.Example.A617Transaction.ClockTransfer
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The fourth and fifth sources are rotated into independent innovations
for the twin cost values. Every other original row is retained. -/
def independentMatrix (ε : ℝ) (c : Coord) (j : Fin 5) : ℝ :=
  (constantNoise ε).matrix c j+if j=4 then ε*contrastDirection c else 0

def independentMind (ε : ℝ) : EquationInstance 3 2 Unit (Fin 2) (Fin 5) :=
  {mind ε with amplitude := fun _ ↦ independentMatrix ε}

theorem independentAdmission {ε : ℝ} (hε : 0 < ε) : InstanceAdmission (independentMind ε) := by
  refine {admission hε with
    amplitude_lipschitz := fun _ _ ↦ ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := ?_}
  · refine ⟨‖independentMatrix ε‖,fun z _ i ↦ ?_⟩
    exact norm_le_pi_norm (independentMatrix ε) _
  · intro z _ i hz
    have he := congrFun hz 0
    exact hε.ne' (by simpa [independentMind,independentMatrix,constantNoise,base,source] using he)
  · intro z _ i j hz
    have he := congrFun hz 1
    exact hε.ne' (by simpa [independentMind,independentMatrix,constantNoise,base,source] using he)
  · intro z _ i t hz
    have he := congrFun (congrFun hz 0) 2
    exact hε.ne' (by simpa [independentMind,independentMatrix,constantNoise,base,source] using he)
  · intro z i l j
    simp [independentMind,independentMatrix,constantNoise,base,contrastDirection]

def independentNoise (ε : ℝ) : ConstantInstanceNoise (independentMind ε) :=
  ⟨independentMatrix ε,fun _ ↦ rfl⟩

def independentWorld {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    (G : EquationGround Ω (Fin 5)) : ConstructedWorld (independentMind ε) G := {world ε G with}

def independentStart (Δ : ℝ) : PhysicalState 3 2 Unit (Fin 2) :=
  ⟨tilt start.val (Δ/2),tilt_physical start.property _⟩

variable {Ω : Type*} [MeasurableSpace Ω]
def independentData {ε : ℝ} (hε : 0 < ε) (Δ : ℝ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G) :=
  admittedConstantData (independentMind ε) (independentAdmission hε) (independentNoise ε)
    G hG (independentWorld ε G) ⟨fun _ ↦ independentStart Δ,measurable_const⟩

def independentRun {ε : ℝ} (hε : 0 < ε) (Δ : ℝ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G) (ω : Ω) :=
  (independentData hε Δ G hG).toPhysicalNoiseData.globalData ω

end
end MindFormal.A617Transaction.Symmetric
