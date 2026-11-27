import MindFormal.Example.PegAttempt.Reference
import MindFormal.Example.PegAttempt.Records

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Transfer of the full training reference to the very same original
noise event used for the later thought and attempt. All innovations are paid;
the native pulse and actual returned input agree with the reference on this
closed training interval. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem weights_one (c : Coord) : pegPreparationCertificate.weight c = 1 := by
  rcases c with ij | (i | (iba | il)) <;> rfl

theorem weightMap_identity (z : MindState (Fin 3) 1 Unit Unit) :
    weightMap pegPreparationCertificate.weight z = z := by
  funext c
  simp [weightMap,weights_one]

theorem teaching_bound : ‖teaching‖ ≤ 11 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)).mpr
  intro i
  have ho := returnObservation_bounds (initial,false)
  rw [Real.norm_eq_abs,abs_of_nonneg (teaching_nonnegative i)]
  fin_cases i <;> norm_num [teaching]; linarith

theorem row_bill (c : Coord) : ∑ j, |constantNoise.matrix c j| ≤ epsilon := by
  have hh (j : Fin 15) : constantNoise.matrix c j =
      if noisy c then (if j = source c then epsilon else 0) else 0 :=
    loading (0,0,0) c j
  simp_rw [hh]
  cases noisy c
  · simpa using epsilon_pos.le
  · rw [Finset.sum_eq_single (source c)]
    · simp [abs_of_pos epsilon_pos]
    · intro j _ hj
      simp [hj]
    · simp

theorem training_error_small {d : MindDriftData (Fin 3) 1 Unit Unit}
    (hd : PhysicalCoefficientRegularity d) :
    learningContractionError d hd trainingHorizon 11 1 1 1 2 1 0
      (1/1000000000000) 0 0 ≤ 1/10000000000 := by
  have he : Real.exp (1/10 : ℝ) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (1/10 : ℝ) ≤ 1)).trans
      (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  norm_num [learningContractionError,trainingHorizon,gronwallBound]
  change max 0 ((1/250000000000 : ℝ) * (Real.exp (1/10 : ℝ) - 1)) +
    1/500000000000 ≤ 1/10000000000
  have hm : max 0 ((1/250000000000 : ℝ) * (Real.exp (1/10 : ℝ) - 1)) ≤
      1/100000000000 := max_le (by norm_num) (by linarith)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G)
  {ω : Ω} (hω : ω ∈ controlEvent G hG)
local notation "E" => experiment G hG
local notation "R" => StateExperiment.supportHistory (experiment G hG) ω
include hω

theorem driver_preparation (t : ℝ≥0) (ht : t ≤ trainingHorizon) (c : Coord) :
    |(R).driver t c| ≤ 1/1000000000000 := by
  have ht' : (t : ℝ) ≤ 1/10 := ht
  have hc (j : Fin 15) : control j t = 0 := by
    simp only [control,max_eq_right (sub_nonpos.mpr ht'),mul_zero,ite_self]
  have hh := hω.2 t (show t ≤ (E).horizon by
    apply ht.trans
    change trainingHorizon ≤ (102/1000 : ℝ≥0)
    exact_mod_cast (by norm_num : (1/10 : ℝ) ≤ 102/1000)) c
  simp only [hc,mul_zero,Finset.sum_const_zero,sub_zero] at hh
  exact hh.trans (by
    have hb := mul_le_mul_of_nonneg_right (row_bill c) (by norm_num : (0 : ℝ) ≤ 1/10000)
    norm_num [epsilon] at hb
    exact hb)

theorem training_close : ∀ t : HorizonTime (trainingHorizon : ℝ),
    ‖(R).state t - trainingReference.path t‖ ≤ 1/10000000000 := by
  let D := (R).toFinite trainingHorizon
  have hstate (t : HorizonTime (trainingHorizon : ℝ)) :
      D.response D.coupledHistory t = (R).state t := by
    have he := physicalGlobal_state_eq R trainingHorizon t t.property
    exact ((Set.IccExtend_val trainingHorizon.coe_nonneg _ t).symm.trans he.symm)
  have hu (t : ℝ) (ht : t ∈ Icc 0 (trainingHorizon : ℝ)) :
      D.coupledInput t = teaching := by
    change ((R).toFinite trainingHorizon).world.input
      (((R).toFinite trainingHorizon).coupledHistory false).val t = teaching
    rw [← physicalGlobal_input_eq R trainingHorizon t ht]
    exact input_preparation G hG hω t ht
  have hq (t : ℝ) (ht : t ∈ Icc 0 (trainingHorizon : ℝ)) :
      D.coupledMode t = 0 := by
    have he : D.coupledMode t = (R).pulse t :=
      (funext (physicalGlobal_pulse_eq R trainingHorizon t ht)).symm
    rw [he]
    exact focus_zero_preparation G hG hω t ht
  have hc := pegPreparationRational.certificate_corridor training_certified
    pegPreparationCertificate_corridor (μ := 1) (by
      intro k hk
      exact (pegPreparationCertificate_mu k hk).trans (by norm_num))
  have hend : (pegPreparationRational.breaks pegPreparationRational.schedule.length : ℝ) =
      (trainingHorizon : ℝ) := by
    rw [schedule_length,schedule_end]
    change ((1/10 : ℚ) : ℝ) = (1/10 : ℝ)
    norm_num
  rw [hend,show ((9289/100000000 : ℚ) : ℝ) = (9289/100000000 : ℝ) by norm_num] at hc
  norm_num only [Rat.cast_one,Rat.cast_ofNat] at hc
  have he := coupled_learning_contraction D trainingReference pegPreparationCertificate.weight
    (U := 11) (B := 1) (C := 1) (W := 1) (wmin := 1) (Kw := 2) (μ := 1)
    (r := 9289/100000000) (d0 := 0) (dw := 1/1000000000000) (Δu := 0) (Δq := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by intro c; rw [weights_one]; norm_num)
    (by intro c; rw [weights_one]; norm_num) (by norm_num) (by norm_num)
    reference_bound (by intro t ht; rw [hu t ht]; exact teaching_bound)
    (fun _ _ ↦ teaching_bound) (by change ‖start.val-start.val‖ ≤ 0; simp)
    (by
      intro t
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/1000000000000)).mpr
      intro c
      exact driver_preparation G hG hω ⟨t,t.property.1⟩ t.property.2 c)
    (by
      intro t
      have hh : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-trainingReference.input s‖) = 0 := by
        calc
          _ = ∫ _ in (0 : ℝ)..(t : ℝ), (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le t.property.1] at hs
            change ‖D.coupledInput s-trainingReference.input s‖ = 0
            rw [hu s ⟨hs.1,hs.2.trans t.property.2⟩]
            change ‖teaching-teaching‖ = 0
            simp
          _ = 0 := by simp
      exact hh.le)
    (by
      intro t
      have hh : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-trainingReference.mode s‖) = 0 := by
        calc
          _ = ∫ _ in (0 : ℝ)..(t : ℝ), (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le t.property.1] at hs
            change ‖D.coupledMode s-trainingReference.mode s‖ = 0
            rw [hq s ⟨hs.1,hs.2.trans t.property.2⟩]
            change ‖(0 : Fin 3 → ℝ)-0‖ = 0
            simp
          _ = 0 := by simp
      exact hh.le)
    (by norm_num)
    (by
      intro t ht z hz hzr
      apply (hc t ht z z
        hz hz hzr hzr).1)
    (by
      intro t ht z z' hz hz' hzr hz'r
      exact (hc t ht
        z z' hz hz' hzr hz'r).2)
    ((training_error_small D.regular).trans_lt (by norm_num))
  intro t
  have he' := he t
  rw [hstate,weightMap_identity] at he'
  exact he'.trans (training_error_small D.regular)

theorem acquired_on_event : (1/200000 : ℝ) ≤
    mindRelation ((R).state (1/10)) 1 0 := by
  have he := training_close G hG hω ⟨1/10,by norm_num,le_rfl⟩
  have hc := (norm_le_pi_norm ((R).state (1/10) -
    trainingReference.path ⟨1/10,by norm_num,le_rfl⟩) (.inl (1,0))).trans he
  change |mindRelation ((R).state (1/10)) 1 0 -
    mindRelation (trainingReference.path _) 1 0| ≤ _ at hc
  linarith [(abs_le.mp hc).1,reference_acquired]

end
end MindFormal.PegAttempt
