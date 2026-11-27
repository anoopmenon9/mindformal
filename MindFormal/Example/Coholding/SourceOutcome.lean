import MindFormal.Example.Coholding.SourceReads
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: assemble the finite source's complete noisy comparison. All
target, cutoff, activity, awareness and native-record conclusions below
are proved on the same measurable event for both arms. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def zeroTime : HorizonTime (shortHorizon : ℝ) := ⟨0,⟨le_rfl,shortHorizon.coe_nonneg⟩⟩

def actualTarget (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) : ℝ :=
  sourceTarget joint epsilon (((experiment joint e he G hG).supportHistory ω).state t)

theorem paired_target_error (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap)
    (t : HorizonTime (shortHorizon : ℝ)) :
    |(actualTarget true e he G hG ω t-actualTarget false e he G hG ω t)-
      referenceTargetDifference epsilon t| ≤ 2000002*errorCap := by
  have hj := target_tube_error true e he G hG ω (hclose true) t
  have hs := target_tube_error false e he G hG ω (hclose false) t
  have hb := window_box epsilon_positive.le epsilon_small t
  have hid : sourceTarget true epsilon (approximate true epsilon t)-
      sourceTarget false epsilon (approximate false epsilon t) = referenceTargetDifference epsilon t := by
    rw [reference_target_read true hb.1 hb.2,reference_target_read false hb.1 hb.2]
    unfold referenceTargetDifference
    ring
  unfold actualTarget
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hj).1,(abs_le.mp hj).2,(abs_le.mp hs).1,(abs_le.mp hs).2]

theorem actual_target_coefficients (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap) :
    |actualTarget true e he G hG ω 0-actualTarget false e he G hG ω 0+(epsilon : ℝ)/101| ≤
      1000001*(epsilon : ℝ)^2 ∧
    |actualTarget true e he G hG ω lateTime-actualTarget false e he G hG ω lateTime-
        (149/5050)*(epsilon : ℝ)| ≤ 1000001*(epsilon : ℝ)^2 ∧
    actualTarget true e he G hG ω 0 < actualTarget false e he G hG ω 0 ∧
    actualTarget false e he G hG ω crossTime < actualTarget true e he G hG ω crossTime ∧
    actualTarget false e he G hG ω lateTime < actualTarget true e he G hG ω lateTime := by
  have heps : (epsilon : ℝ) ∈ Icc (0 : ℝ) (1/1000000) := by norm_num [epsilon]
  have ha := printed_target_bound 0 heps
  have hb := printed_target_bound 1 heps
  have hc := printed_target_bound 2 heps
  norm_num [comparisonScale,targetLeading] at ha hb hc
  rw [mul_comm (epsilon : ℝ) 15] at hb
  rw [mul_comm (epsilon : ℝ) 40] at hc
  have h0 := paired_target_error e he G hG ω hclose zeroTime
  have h15 := paired_target_error e he G hG ω hclose crossTime
  have h40 := paired_target_error e he G hG ω hclose lateTime
  change |(actualTarget true e he G hG ω 0-actualTarget false e he G hG ω 0)-
    referenceTargetDifference epsilon 0| ≤ _ at h0
  have hsmall : 2000002*errorCap ≤ (epsilon : ℝ)^2 := by norm_num [errorCap,epsilon]
  have hb0 : |actualTarget true e he G hG ω 0-actualTarget false e he G hG ω 0+(epsilon : ℝ)/101| ≤
      1000001*(epsilon : ℝ)^2 := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp ha).1,(abs_le.mp ha).2]
  have hb40 : |actualTarget true e he G hG ω lateTime-actualTarget false e he G hG ω lateTime-
      (149/5050)*(epsilon : ℝ)| ≤ 1000001*(epsilon : ℝ)^2 := by
    rw [late_time_value] at ⊢ h40
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h40).1,(abs_le.mp h40).2,(abs_le.mp hc).1,(abs_le.mp hc).2]
  have hm0 : 1000001*(epsilon : ℝ)^2 < (epsilon : ℝ)/101 := by norm_num [epsilon]
  have hm40 : 1000001*(epsilon : ℝ)^2 < (149/5050)*(epsilon : ℝ) := by norm_num [epsilon]
  have hm15 : 1000000*(epsilon : ℝ)^2+2000002*errorCap < (197/40400)*(epsilon : ℝ) := by
    norm_num [epsilon,errorCap]
  refine ⟨hb0,hb40,by linarith [(abs_le.mp hb0).2],?_,by linarith [(abs_le.mp hb40).1]⟩
  rw [cross_time_value] at ⊢ h15
  linarith [(abs_le.mp h15).1,(abs_le.mp hb).1]

theorem reference_target_positive (joint : Bool)
    (t : HorizonTime (shortHorizon : ℝ)) :
    (epsilon : ℝ)/4 ≤ sourceTarget joint epsilon (approximate joint epsilon t) := by
  have hb := window_box epsilon_positive.le epsilon_small t
  have hi := raw_input_ge_input joint hb.1 hb.2 sourceFocus source_focus_bounds 0
  norm_num [sourceInput] at hi
  have hp := pool_bounds joint hb.1 hb.2 sourceFocus source_focus_bounds
  rw [reference_target_read joint hb.1 hb.2]
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ (by linarith [hp.1] : 0 < referencePool joint epsilon t sourceFocus)).mpr
  have hm := mul_le_mul_of_nonneg_left hp.2
    (show 0 ≤ (epsilon : ℝ)/4+(epsilon : ℝ)/6 by norm_num [epsilon])
  have he : (epsilon : ℝ)^2 ≤ (epsilon : ℝ)/6 := by norm_num [epsilon]
  nlinarith

theorem actual_targets_positive (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap)
    (t : HorizonTime (shortHorizon : ℝ)) :
    (epsilon : ℝ)/8 < actualTarget joint e he G hG ω t := by
  have herror := target_tube_error joint e he G hG ω hclose t
  have hsmall : 1000001*errorCap < (epsilon : ℝ)/8 := by norm_num [errorCap,epsilon]
  have hr := reference_target_positive joint t
  unfold actualTarget
  linarith [(abs_le.mp herror).1]

end
end MindFormal.CoholdingSource
