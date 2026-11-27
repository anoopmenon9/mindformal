import MindFormal.Example.UnconfinedLearning.GaussianIncrements
import MindFormal.Tools.GaussianStationarity
set_option linter.style.header false

/-! Arbitrary physical preparations on the original ground. The adapter
still has the original zero stream bit and empty entering native records.
Consequently these results alone do not establish 19.50.3, which quantifies
over the entire sufficient current state, including both refractory remainders.
-/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def enteringData (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (start : EquationStart G 1 2 Unit Unit) :
    ConstantAmplitudeData Ω 1 2 Unit Unit Coord :=
  admittedConstantData (mind ε) (admission ε hε) (constantNoise ε) G hG
    (world ε hε G) start

def enteringGlobal (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (start : EquationStart G 1 2 Unit Unit) (ω : Ω) :
    PhysicalGlobalData 1 2 Unit Unit :=
  (enteringData ε hε G hG start).toPhysicalNoiseData.globalData ω

theorem contrast_measurable : Measurable (contrast : MindState (Fin 1) 2 Unit Unit → ℝ) :=
  (measurable_pi_apply (valueCoord 0)).sub
    ((measurable_pi_apply (valueCoord 1)).div_const 2)

theorem ae_entering_contrast (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (start : EquationStart G 1 2 Unit Unit) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      contrast ((enteringGlobal ε hε G hG start ω).state t) =
        contrast (start.state ω).val + ε * Real.sqrt (5/4:ℝ) * brownian G t.toNNReal ω := by
  filter_upwards [physicalBrownian_global_identification
    (enteringData ε hε G hG start).toPhysicalNoiseData] with ω hi
  intro t ht
  rw [global_contrast ε _ (by rfl) t ht, physicalGlobal_state_zero]
  have hd : (enteringGlobal ε hε G hG start ω).driver t.toNNReal =
      ((constantNoise ε).noise G).driver.path t.toNNReal ω := hi.1 _
  rw [hd]
  change contrast (start.state ω).val +
    (((constantNoise ε).noise G).driver.path t.toNNReal ω (valueCoord 0) -
      ((constantNoise ε).noise G).driver.path t.toNNReal ω (valueCoord 1) / 2) = _
  rw [driver_value,driver_value]
  have hs : Real.sqrt (5/4:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  dsimp only [brownian]
  field_simp

/-- No moment assumption on the physical preparation. This does not cover
arbitrary entering stream bits or unfinished native clock durations. -/
theorem entering_not_stationary (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (start : EquationStart G 1 2 Unit Unit)
    (t : ℝ≥0) (ht : 0 < t) :
    ¬ IdentDistrib (fun ω ↦ contrast (start.state ω).val)
      (fun ω ↦ contrast ((enteringGlobal ε hε G hG start ω).state t)) G.μ G.μ := by
  let := G.probability
  let X := fun ω ↦ contrast (start.state ω).val
  let Y := fun ω ↦ ε * Real.sqrt (5/4:ℝ) * (brownian G (0+t) ω - brownian G 0 ω)
  have hm : Measurable[G.filtration 0] X := contrast_measurable.comp start.measurable
  have hma : Measurable X := hm.mono (G.filtration.le 0) le_rfl
  have hi : IndepFun X Y G.μ := contrast_increment_fresh ε G 0 t X hm
  have hY : HasLaw Y (gaussianReal 0 (contrastVariance ε t)) G.μ :=
    contrast_increment_law ε G 0 t
  have hv : 0 < contrastVariance ε t := by
    change 0 < 5*ε^2*(t:ℝ)/4
    positivity
  have hn := not_identDistrib_add_gaussian hma.aemeasurable hi hY hv
  intro hsame
  apply hn
  apply hsame.trans
  apply IdentDistrib.of_ae_eq hsame.aemeasurable_snd
  filter_upwards [ae_entering_contrast ε hε G hG start,
    (brownian_law G).eval_zero_ae_eq_zero] with ω he hz
  rw [he t t.coe_nonneg]
  simp only [X,Y,zero_add,hz,sub_zero,Real.toNNReal_coe]

end
end MindFormal.UnconfinedLearning
