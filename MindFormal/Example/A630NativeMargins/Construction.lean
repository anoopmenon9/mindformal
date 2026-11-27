import MindFormal.Example.A630NativeMargins.Instance
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def world (γ ε : ℝ) (G : EquationGround Ω (Fin 3)) (negative : Bool) :
    ConstructedWorld (mind γ ε) G where
  world := fun _ _ _ _ ↦ input negative
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := .of_forall fun _ _ _ _ _ ↦
      ⟨1, by norm_num, fun _ _ ↦ by
        cases negative <;> norm_num [strictPastInput, input]⟩ }
  nonnegative := fun _ _ _ _ _ ↦ by
    intro i
    cases negative <;> norm_num [strictPastInput, input]
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Both complete native learning families are constructed from the
original independent Brownian ground, with empty entering event records. -/
def data {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (negative : Bool) :
    ConstantAmplitudeData Ω 1 1 Unit Unit (Fin 3) :=
  admittedConstantData (mind γ ε) (admission hγ hε) (constantNoise γ ε) G hG
    (world γ ε G negative) ⟨fun _ ↦ start negative, measurable_const⟩

theorem complete_run {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) (negative : Bool) :
    (data hγ hε G hG negative).toPhysicalBrownianData.EvaluatedCompleteRun :=
  completeRun_constantAmplitude _

def global {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (negative : Bool) (ω : Ω) :
    PhysicalGlobalData 1 1 Unit Unit :=
  (data hγ hε G hG negative).toPhysicalNoiseData.globalData ω

theorem global_start {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (ω : Ω) : (global hγ hε G hG negative ω).state 0 = (start negative).val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem global_input {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ,
      (global hγ hε G hG negative ω).input t = fun _ ↦ input negative := by
  filter_upwards [physicalBrownian_global_identification
    (data hγ hε G hG negative).toPhysicalNoiseData] with ω hω t
  change (global hγ hε G hG negative ω).read (max t 0) _ = _
  dsimp only [global]
  rw [hω.2.1]
  rfl

theorem global_focus {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (ω : Ω) (t : ℝ) : (global hγ hε G hG negative ω).pulse t = 0 := by
  let D := global hγ hε G hG negative ω
  have hn (k : ℕ) : ((D.native t true).search k).event = none := by
    cases he : ((D.native t true).search k).event with
    | none => rfl
    | some p =>
      have ha := ((D.native t true).search k).attained p.1 p.2 he |>.2.2
      change 0 ≤ min (mindActivity (D.realPath p.1).val p.2 - 1/8) (0-1) at ha
      have hb := (le_min_iff.mp ha).2
      norm_num at hb
  funext i
  change nativeFocusPulse (D.native t true) t i = 0
  simp [nativeFocusPulse, hn]

theorem driver_coordinates {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (t : ℝ≥0) (ω : Ω) :
    (data hγ hε G hG negative).toPhysicalNoiseData.driver.path t ω =
      fun c ↦ match c with
      | .inl _ => ε * G.brownian 0 t ω
      | .inr (.inl _) => ε * G.brownian 1 t ω
      | .inr (.inr (.inl _)) => ε * G.brownian 2 t ω
      | .inr (.inr (.inr _)) => 0 := by
  change ((constantNoise γ ε).noise G).driver.path t ω = _
  funext c
  rcases c with _ | (_ | (_ | _)) <;>
    simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise, constantNoise,
      baseMatrix, Fin.sum_univ_succ]

end
end MindFormal.A630NativeMargins.Learning
