import MindFormal.Chapters.Ch20.OmissionTests.L84.ContinuedReference

set_option linter.style.header false

/-! Every native held-focus control field for the continued member of
the paired program. Admission and the known input were built before this
control; neither a native focus pulse nor an outcome is a premise. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

def continuedControl (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    LearningHeldControl
      (pairedExperiment hν hlam G hG (pairedNoise hν hlam) (paired_noise_positive hν hlam) true
        ).data.toPhysicalBrownianData (fun _ ↦ continuedReference hν hlam 1) where
  U := continuedInputBound
  B := continuedReferenceBound hν hlam
  C := 1
  d0 := 0
  dw := 20*pairedNoise hν hlam
  Δu := 0
  εu := 0
  hU := by norm_num [continuedInputBound,maskPeak]
  hB := norm_nonneg _
  hC := by norm_num
  hd0 := le_rfl
  hdw := by positivity [paired_noise_positive hν hlam]
  hΔu := le_rfl
  levels := fun _ ↦ 20
  levels_pos := fun _ ↦ by norm_num
  rows := fun c ↦ by
    change (∑ _ : Unit, |pairedNoise hν hlam *
      (match c with | .inr (.inr (.inr _)) => 0 | _ => 1)| * 20) ≤ _
    rcases c with c | (c | (c | c)) <;>
      simp [abs_of_pos (paired_noise_positive hν hlam),
        (paired_noise_positive hν hlam).le,mul_comm]
  world := {ω | (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
    (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData.Good ω}
  world_measurable := by
    let S := (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData
    exact (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  world_mass := by
    let S := (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData
    have : IsProbabilityMeasure S.μ := G.probability
    change 1-0 ≤ S.μ.real {ω | S.Good ω}
    rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
    simp
  reference_bound := fun _ t ↦ ContinuousMap.norm_coe_le_norm _ t
  reference_input := fun _ t ht ↦ by
    rw [continued_reference_input hν hlam 1 ht]
    exact paired_input_bound true ht.1
  start_bound := fun _ ↦ by
    change ‖omissionStart-(continuedReference hν hlam 1).start.val‖ ≤ 0
    rw [continued_reference_start]
    simp
  input_bound := fun ω hω t ht ↦ by
    rw [paired_actual_input hν hlam G hG _ _ true ω hω ht.1]
    exact paired_input_bound true ht.1
  input_error := fun ω hω t ↦ by
    have he : (∫ s in (0:ℝ)..t,
        ‖((pairedExperiment hν hlam G hG (pairedNoise hν hlam)
          (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData.globalData ω).input s-
          (continuedReference hν hlam 1).input s‖) = ∫ _s in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [paired_actual_input hν hlam G hG _ _ true ω hω hs.1,
        continued_reference_input hν hlam 1 ⟨hs.1,hs.2.trans t.property.2⟩]
      simp
    rw [he]
    simp
  held := some 2
  mode := fun _ _ _ ↦ rfl
  closure := (paired_noise_corridor hν hlam).trans_lt (by norm_num)
  margins := fun _ t ht y hy i ↦ by
    have herr := paired_noise_corridor hν hlam
    change ‖y.val-(continuedReference hν hlam 1).path.IccExtend (3:ℝ≥0).coe_nonneg t‖ ≤
      learningCorridorError (exposureInstance hν hlam 1).drift
        (exposure_physical_regular hν hlam) 3 continuedInputBound
        (continuedReferenceBound hν hlam) 1 0 (20*pairedNoise hν hlam) 0 0 at hy
    have hy' := hy.trans herr
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ ht,continued_reference_path] at hy'
    change 0 ≤ min (mindActivity y.val i-(↑(0:ℚ)))
      ((exposureInstance hν hlam (pairedNoise hν hlam)).reads.attention
        (physicalReadState i y)-(↑(1/2:ℚ))) ↔ some (2:Fin 6) = some i
    rw [exposure_attention]
    norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,sub_zero]
    exact masked_focus_margins y t hy' i

theorem continued_control_error (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    (continuedControl hν hlam G hG).error ≤ 1/1000 := paired_noise_corridor hν hlam

theorem continued_control_failure (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    (continuedControl hν hlam G hG).failure ≤ 2/51 := by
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
