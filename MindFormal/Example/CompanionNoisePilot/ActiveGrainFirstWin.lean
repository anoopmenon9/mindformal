import MindFormal.Example.CompanionNoisePilot.ActiveGrain
import MindFormal.Run.CompanionNoisePilot.GrainWinProtocol
import MindFormal.Run.CompanionNoisePilot.GrainWinCorridor
import MindFormal.Run.CompanionNoisePilot.GrainControl
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Each fine label has positive original-measure probability to be the
actual positive-time first native winner. The initial x=r>0 and constant-U
preparation is primitive. Controls, full drift subtraction, all four source
tubes, reflection and simultaneous-focus/action transfer are constructed.
The whole-run active conjugacy and original driver identities are joint. -/
theorem active_grain_positive_first {Ω : Type*} [MeasurableSpace Ω]
    (F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4))
    (C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    [IsProbabilityMeasure F.μ] {γ : ℝ} {ε : Fin 2 → ℝ}
    {x w U : ℝ} {z : Fin 2 → ℝ} (P : GrainWinProtocol F C γ ε x w z U) :
    F.EvaluatedCompleteRun ∧ C.EvaluatedCompleteRun ∧
    (∀ᵐ ω ∂F.μ,
      (∀ t, (F.globalData ω).driver t = F.driver.path t ω) ∧
      (∀ t, (C.globalData ω).driver t = C.driver.path t ω) ∧
      GrainRunCertificate (F.globalData ω) (C.globalData ω)) ∧
    ∀ i : Fin 2, 0 < F.μ {ω | ∃ t ∈ Ioc (0 : ℝ) 1,
      (F.globalData ω).finiteEvent 1 false 0 = some (t,i)} := by
  classical
  have hall := active_grain_native F C P.toGrainProtocol
  refine ⟨hall.1,hall.2.1,hall.2.2,?_⟩
  intro i
  have hgood : ∀ᵐ ω ∂F.μ, F.Good ω ∧ C.Good ω := by
    have hc : ∀ᵐ ω ∂F.μ, C.Good ω := by
      rw [← P.measure]
      exact physicalBrownian_good_ae C
    exact (physicalBrownian_good_ae F).and hc
  obtain ⟨ω0,hω0⟩ := hgood.exists
  let D0 := (C.globalData ω0).toFinite (⟨1,by norm_num⟩ : ℝ≥0)
  have S0 : GrainReferenceData D0 x w z U := P.reference_data ω0 hω0.2
  let c : ℝ := min (1 / 4) (min ((1 - (x + z 0)) / 8) ((1 - (x + z 1)) / 8))
  have hc : 0 < c := lt_min (by norm_num) (lt_min
    (div_pos (by linarith [P.scores_below 0]) (by norm_num))
    (div_pos (by linarith [P.scores_below 1]) (by norm_num)))
  have hc1 : c ≤ 1 / 4 := min_le_left _ _
  have hcgap (j : Fin 2) : 4 * c ≤ 1 - (x + z j) := by
    fin_cases j
    · change 4 * c ≤ 1 - (x + z 0)
      have h : c ≤ (1 - (x + z 0)) / 8 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith [P.scores_below 0]
    · change 4 * c ≤ 1 - (x + z 1)
      have h : c ≤ (1 - (x + z 1)) / 8 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith [P.scores_below 1]
  let K : ℝ := fullBoxLipschitz D0.data D0.regular (2 * U) (‖grainProposal x w z i‖ + c)
  let dw : ℝ := c / (4 * Real.exp (2 * K))
  have hdw : 0 < dw := div_pos hc (mul_pos (by norm_num) (Real.exp_pos _))
  have hclose : 2 * dw * Real.exp (2 * K) < c := by
    calc
      2 * dw * Real.exp (2 * K) = c / 2 := by
        dsimp [dw]
        field_simp
        ring
      _ < c := by linarith
  let R := grainReference D0 P.x_pos.le w z i
  have hp := grain_original_control_tube P.sources P.γ_pos.ne'
    (fun j ↦ (P.ε_pos j).ne') R (grainReference_zero S0 P.x_pos.le i)
      (grainReference_trace S0 P.x_pos.le i) hdw
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [hgood] with ω hω hTube
  let D := (C.globalData ω).toFinite (⟨1,by norm_num⟩ : ℝ≥0)
  have S : GrainReferenceData D x w z U := P.reference_data ω hω.2
  have hdriver (t : HorizonTime 1) :
      D.driver t = constantLoading (coarseGrainMatrix γ ε) F.noise.brownian
        ⟨t,t.property.1⟩ ω := by
    change (C.globalData ω).driver ⟨t,t.property.1⟩ = _
    simp only [PhysicalNoiseData.globalData,hω.2,dite_true,ContinuousMap.coe_mk]
    change constantLoading C.noise.matrix C.noise.brownian _ ω = _
    rw [P.coarse_matrix,P.brownian]
  have hdr (t : HorizonTime 1) : ‖D.driver t - grainReference D P.x_pos.le w z i t‖ ≤ dw := by
    have hr : grainReference D P.x_pos.le w z i = R := grainReference_congr S S0 _ i
    rw [hdriver t,hr]
    exact hTube t
  have hK := grain_reference_box (S.data.trans S0.data.symm) (2 * U)
    (‖grainProposal x w z i‖ + c)
  have hcl : 2 * dw * Real.exp (2 *
      (fullBoxLipschitz D.data D.regular (2 * U) (‖grainProposal x w z i‖ + c) : ℝ) *
        (⟨1,by norm_num⟩ : ℝ≥0)) < c := by
    simpa only [hK,NNReal.coe_mk,mul_one,K] using hclose
  exact grain_win_corridor
    (P.toGrainProtocol.path_pair ω hω.1 hω.2 (⟨1,by norm_num⟩ : ℝ≥0))
    S P.x_pos P.U_nonneg P.scores_below i hc hc1 hcgap hdw.le hdr hcl

end
end MindFormal.CompanionNoisePilot
