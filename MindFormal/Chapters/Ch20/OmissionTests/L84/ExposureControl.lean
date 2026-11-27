import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureExperiment

set_option linter.style.header false

/-! All fields of the admitted exposure's native held-focus control.
Its error and event mass are computed from the primitive construction. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

theorem exposure_attention (noise : ℝ) (y : NativeReadState 1 Unit) :
    (exposureInstance hν hlam noise).reads.attention y = y.val.1 := by
  simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply]

/-- No trajectory, pulse, native record or desired probability is supplied
as a control field: input, start, coefficient constant and margins are proved. -/
def exposureControl (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    LearningHeldControl (exposureExperiment hν hlam G hG).data.toPhysicalBrownianData
      (fun _ ↦ exposureHeldReference hν hlam 1 3) where
  U := 200000
  B := exposureReferenceBound hν hlam
  C := 1
  d0 := 0
  dw := 20*exposureNoise hν hlam
  Δu := 0
  εu := 0
  hU := by norm_num
  hB := norm_nonneg _
  hC := by norm_num
  hd0 := le_rfl
  hdw := by positivity [(exposure_noise_budget hν hlam).1]
  hΔu := le_rfl
  levels := fun _ ↦ 20
  levels_pos := fun _ ↦ by norm_num
  rows := fun c ↦ by
    change (∑ _ : Unit, |exposureNoise hν hlam *
      (match c with | .inr (.inr (.inr _)) => 0 | _ => 1)| * 20) ≤ _
    rcases c with c | (c | (c | c)) <;>
      simp [abs_of_pos (exposure_noise_budget hν hlam).1,
        (exposure_noise_budget hν hlam).1.le,mul_comm]
  world := {ω | (exposureExperiment hν hlam G hG).data.toPhysicalBrownianData.Good ω}
  world_measurable :=
    ((exposureExperiment hν hlam G hG).data.toPhysicalBrownianData.filtration.le 0)
      _ (physicalBrownian_good_measurable _)
  world_mass := by
    let S := (exposureExperiment hν hlam G hG).data.toPhysicalBrownianData
    have : IsProbabilityMeasure S.μ := G.probability
    change 1-0 ≤ S.μ.real {ω | S.Good ω}
    rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
    simp
  reference_bound := fun _ t ↦ ContinuousMap.norm_coe_le_norm _ t
  reference_input := fun _ t ht ↦ by
    rw [exposureHeld_input]
    exact exposure_known_input_bound ht.1
  start_bound := fun _ ↦ by
    change ‖(exposureHeldReference hν hlam 1 3).start.val-
      (exposureHeldReference hν hlam 1 3).start.val‖ ≤ 0
    simp
  input_bound := fun ω hω t ht ↦ by
    rw [exposure_actual_input hν hlam G hG ω hω t ht.1]
    exact exposure_known_input_bound ht.1
  input_error := fun ω hω t ↦ by
    have he : (∫ s in (0:ℝ)..t,
        ‖((exposureExperiment hν hlam G hG).data.toPhysicalBrownianData.globalData ω).input s-
          (exposureHeldReference hν hlam 1 3).input s‖) = ∫ _s in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [exposure_actual_input hν hlam G hG ω hω s hs.1,exposureHeld_input]
      simp
    rw [he]
    simp
  held := some 2
  mode := fun _ _ _ ↦ rfl
  closure := by
    change learningCorridorError (exposureInstance hν hlam 1).drift
      (exposure_physical_regular hν hlam) 3 200000 (exposureReferenceBound hν hlam) 1
      0 (20*exposureNoise hν hlam) 0 0 < 1
    rw [(exposure_noise_budget hν hlam).2]
    norm_num
  margins := fun _ t ht y hy i ↦ by
    change ‖y.val-(exposureHeldReference hν hlam 1 3).path.IccExtend (3:ℝ≥0).coe_nonneg t‖ ≤
      learningCorridorError (exposureInstance hν hlam 1).drift
        (exposure_physical_regular hν hlam) 3 200000 (exposureReferenceBound hν hlam) 1
        0 (20*exposureNoise hν hlam) 0 0 at hy
    rw [(exposure_noise_budget hν hlam).2] at hy
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ ht,exposureHeld_path] at hy
    change 0 ≤ min (mindActivity y.val i-(↑(0:ℚ)))
      ((exposureInstance hν hlam (exposureNoise hν hlam)).reads.attention
        (physicalReadState i y)-(↑(1/2:ℚ))) ↔ some (2:Fin 6) = some i
    rw [exposure_attention]
    norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,sub_zero]
    exact exam_focus_margins y t hy i

theorem exposureControl_error (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    (exposureControl hν hlam G hG).error = 1/1000 :=
  (exposure_noise_budget hν hlam).2

/-- All required rows use the same original source, with source level
twenty at horizon three. The joint event pays this finite union once. -/
theorem exposureControl_failure (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    (exposureControl hν hlam G hG).failure ≤ 2/51 := by
  apply (min_le_right _ _).trans
  change 0+sourceExcursionFailure 3 (fun _ : Unit ↦ 20) ≤ 2/51
  have hex : (51:ℝ) ≤ Real.exp (200/3) := by
    linarith [Real.add_one_le_exp (200/3:ℝ)]
  have hsmall : Real.exp (-(200/3)) ≤ 1/51 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hex
  norm_num [sourceExcursionFailure]
  linarith

end
end MindFormal.OmissionTests.L84
