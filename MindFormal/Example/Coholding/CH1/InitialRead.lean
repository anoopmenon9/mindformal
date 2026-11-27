import MindFormal.Example.Coholding.CH1.Mechanisms
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The initial cost uses the actual pre-return input. The later drive
also has a strictly positive contribution from the learned values. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal

def firstInputQ (joint : Bool) : Fin 3 → ℚ :=
  ![epsilon-epsilon^2,if joint then epsilon else 0,0]

def initialTargetE (joint : Bool) : RExpr Coord :=
  targetE (.const epsilon) (fun c ↦ .var c) (fun i ↦ .const (firstInputQ joint i)) focusOfE 0

def initialTargetQ (joint : Bool) : ℚ := (initialTargetE joint).evalQ (initialQ joint epsilon)

set_option maxRecDepth 16000 in
theorem initial_cost_check : 0 < initialTargetQ true ∧
    initialTargetQ true < initialTargetQ false := by decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_target_formula (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) :
    nativeTarget joint e he G hG ω t =
      explicitTarget epsilon (((run joint e he G hG).supportHistory ω).input t)
        (((run joint e he G hG).supportHistory ω).pulse t) (actualState joint e he G hG ω t) 0 := by
  dsimp only [nativeTarget]
  rw [assembled_inputs_explicit]
  have hσ : (mind joint epsilon epsilon_positive epsilon_admissible e).drift.activity.σ = 1 := by
    norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hg : (mind joint epsilon epsilon_positive epsilon_admissible e).drift.activity.g = (epsilon:ℝ)/6 := by
    norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
  rw [hσ,hg]
  rfl

theorem initial_target_eq (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω) :
    nativeTarget joint e he G hG ω 0 = (initialTargetQ joint:ℝ) := by
  rw [native_target_formula]
  change explicitTarget epsilon (((run joint e he G hG).supportHistory ω).input 0)
    (((run joint e he G hG).supportHistory ω).pulse 0)
      (((run joint e he G hG).supportHistory ω).state 0) 0 = _
  rw [physicalGlobal_state_zero,
    actual_input joint epsilon epsilon_positive epsilon_admissible e he G hG ω hω 0
      (by exact ⟨le_rfl,finiteHorizon.coe_nonneg⟩),
    (native_short_window joint epsilon epsilon_positive epsilon_admissible e he G hG ω).2.2 0
      (by exact ⟨le_rfl,finiteHorizon.coe_nonneg⟩),held_mode_value]
  rw [initialTargetQ,RExpr.evalQ_cast,initialTargetE,eval_targetE,eval_focusOfE]
  norm_num only [lt_self_iff_false,ite_false,RExpr.eval]
  congr 1
  funext i
  fin_cases i <;> cases joint <;> norm_num [firstInputQ]

theorem initial_actual_cost (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : ∀ joint, (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω) :
    0 < nativeTarget true e he G hG ω 0 ∧
      nativeTarget true e he G hG ω 0 < nativeTarget false e he G hG ω 0 := by
  rw [initial_target_eq true e he G hG ω (hω true),initial_target_eq false e he G hG ω (hω false)]
  exact_mod_cast initial_cost_check

theorem learned_values_affect_drive (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω) :
    (epsilon:ℝ)+(epsilon:ℝ)^2 <
      drive epsilon epsilon 1 (mindValue (actualState true e he G hG ω lateTime) 0) := by
  have hv := (values_actually_change e he G hG ω hc).2.1
  have hp : (0:ℝ) < epsilon := by exact_mod_cast epsilon_positive
  have h0 : 0 < Saturation.magnitude (mindValue (actualState true e he G hG ω lateTime) 0 0 ()) := by
    unfold Saturation.magnitude Saturation.ratio
    exact div_pos (abs_pos.mpr (ne_of_gt hv)) (by positivity)
  have h1 : 0 ≤ Saturation.magnitude (mindValue (actualState true e he G hG ω lateTime) 0 1 ()) :=
    (Saturation.ratio_bounds (abs_nonneg _)).1
  have hr : 0 < Saturation.ratio (epsilon:ℝ) := by
    unfold Saturation.ratio
    exact div_pos hp (by positivity)
  have hm := mul_pos (mul_pos (sq_pos_of_pos hp) hr) (add_pos_of_pos_of_nonneg h0 h1)
  dsimp only [drive]
  nlinarith

theorem focus_drive_increment (u : ℝ) (v : Values) :
    drive epsilon u 1 v-drive epsilon u 0 v = (epsilon:ℝ)^2 ∧
      0 < (epsilon:ℝ)^2 := by
  constructor
  · dsimp only [drive]; ring
  · norm_num [epsilon]

end
end MindFormal.CoholdingCH1
