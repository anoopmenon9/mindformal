import MindFormal.Example.A630NativeMargins.ContinuingReference

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

theorem driver_scale {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (t : ℝ≥0) (ω : Ω) :
    (data hγ hε G hG negative).toPhysicalNoiseData.driver.path t ω =
      ε • (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData.driver.path
        t ω := by
  rw [driver_coordinates, driver_coordinates]
  funext c
  rcases c with _ | (_ | (_ | _)) <;> simp

/-- One common event, before all positive noise scales. Its complement
does not depend on the eventual small-noise parameter. -/
theorem good_scale {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (ω : Ω)
    (good : (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData.Good ω) :
    (data hγ hε G hG negative).toPhysicalNoiseData.Good ω := by
  refine ⟨?_, ?_, good.2.2⟩
  · exact (good.1.const_smul ε).congr (fun t ↦ (driver_scale hγ hε G hG negative t ω).symm)
  · rw [driver_scale hγ hε G hG negative 0 ω, good.2.1, smul_zero]

theorem global_driver_scale {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (ω : Ω)
    (good : (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData.Good ω)
    (t : ℝ≥0) :
    (global hγ hε G hG negative ω).driver t =
      ε • (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData.driver.path
        t ω := by
  classical
  have hg := good_scale hγ hε G hG negative ω good
  change (if hz : (data hγ hε G hG negative).toPhysicalNoiseData.Good ω then
    (⟨fun t ↦ (data hγ hε G hG negative).toPhysicalNoiseData.driver.path t ω, hz.1⟩ :
      C(ℝ≥0, State)) else 0) t = _
  rw [dite_eq_left hg]
  exact driver_scale hγ hε G hG negative t ω

theorem global_input_on_common {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (ω : Ω)
    (good : (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData.Good ω)
    (t : ℝ) :
    (global hγ hε G hG negative ω).input t = fun _ ↦ input negative := by
  classical
  have hg := good_scale hγ hε G hG negative ω good
  change (if (data hγ hε G hG negative).toPhysicalNoiseData.Good ω then _ else _) = _
  rw [ite_eq_left hg]
  rfl

end
end MindFormal.A630NativeMargins.Learning
