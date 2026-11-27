import MindFormal.Example.A617Choice.Continuing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def weakInput : Fin 3 → ℝ := ![1, 1, 1 / 1000]

theorem weak_input_positive : ∀ i, 0 < weakInput i := by
  intro i
  fin_cases i <;> norm_num [weakInput]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A represented alternative can be loaded and retain a positive trace
while its actual normalized field target is zero. This is the full pool
at the actual initial focus pulse and received input. -/
theorem weak_alternative_target {s : ℝ} (hs : 0 < s) (convex : Bool)
    (G : EquationGround Ω (Coord 3)) (hG : CompletedEquationGround G) :
    let P := parameters 3 (by omega) (show (0 : ℝ) < 1 / 1000 by norm_num) hs
    let E := experiment P convex true activityCounter weakInput
      (fun i ↦ (weak_input_positive i).le) G hG
    (∀ᵐ ω ∂G.μ, (E.supportHistory ω).target 2 0 = 0) ∧
    Continuing P convex true activityCounter weakInput
      (fun i ↦ (weak_input_positive i).le) G hG 0 0 := by
  dsimp only
  let P := parameters 3 (by omega) (show (0 : ℝ) < 1 / 1000 by norm_num) hs
  let hu : 0 ≤ weakInput := fun i ↦ (weak_input_positive i).le
  let E := experiment P convex true activityCounter weakInput hu G hG
  have hw := activity_counter_winner (1 / 1000) s (by norm_num) hs convex
  refine ⟨?_, continuing P convex true activityCounter weakInput hu G hG 0 0
    (hw true) (hw false)⟩
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hg
  have hin := own_input_zero P convex true activityCounter weakInput hu G hG ω hg
  have hq := own_initial_pulse P convex true activityCounter weakInput hu G hG 0 (hw true) ω
  have hx := own_start P convex true activityCounter weakInput hu G hG ω
  change normalizedTarget P.activity.σ P.activity.g
    (assembledInputs (mind P convex true).drift ((E.supportHistory ω).input 0)
      ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0)) 2 = 0
  rw [hin, hq, hx]
  let z := assembledInputs (mind P convex true).drift weakInput
    (heldMode (some 0)) activityCounter.val
  have hz : ∀ i, 0 ≤ z i := fun i ↦ (mind P convex true).drift.transform.nonneg _
  have hpool : 1 ≤ pool P.activity.σ z := by
    change 1 ≤ 1 + ∑ i, z i
    have hh : 0 ≤ ∑ i, z i := Finset.sum_nonneg (fun i _ ↦ hz i)
    linarith
  have hpool0 : 0 < pool P.activity.σ z := lt_of_lt_of_le (by norm_num) hpool
  have hz2 : z 2 = 1 / 500 := by
    norm_num [z, assembledInputs, rawInput, mind, EquationInstance.drift, drive,
      activityCounter, entered, mindRelation, mindActivity, mindValue, mindTrace,
      magnitude, Saturation.ratio, heldMode, weakInput, P, parameters, Fin.sum_univ_succ,
      positivePartTransform, oneContentDriftData]
  have hf : z 2 / pool P.activity.σ z ≤ 1 / 10 := by
    apply (div_le_iff₀ hpool0).2
    rw [hz2]
    linarith
  change max (z 2 / pool P.activity.σ z - 1 / 10) 0 = 0
  exact max_eq_right (sub_nonpos.mpr hf)

end
end MindFormal.A617Choice.DescriptionFamily
