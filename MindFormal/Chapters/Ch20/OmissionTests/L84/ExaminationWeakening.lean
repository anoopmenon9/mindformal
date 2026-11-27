import MindFormal.Chapters.Ch20.OmissionTests.L84.ExaminationCoefficients
import MindFormal.Chapters.Ch20.OmissionTests.L84.NativeLaws

set_option linter.style.header false

/-! D2 for the particular original continued program. Coefficient
integrability and the variation identity come from the admitted native
run. Its original relation innovation is bounded by integration by parts. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def continuedEnvelope (b : ℝ) : ℝ :=
  10000*Real.exp (-(7/10 : ℝ)*3)+(90/(7/10 : ℝ))*(1-Real.exp (-(7/10 : ℝ)*3))+2*b

theorem continued_envelope_small {b : ℝ} (hb : b ≤ 1 / 10 ^ 60) :
    continuedEnvelope b+3/100 < 1400 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21/10) 7
  have he8 : (8 : ℝ) < Real.exp (21/10) := by
    norm_num [Finset.sum_range_succ] at he
    linarith
  have hi := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 8) he8
  have hr : Real.exp (-(7/10 : ℝ)*3) < 1/8 := by
    norm_num [Real.exp_neg,←one_div] at ⊢
    exact hi
  dsimp [continuedEnvelope]
  linarith [Real.exp_pos (-(7/10 : ℝ)*3)]

theorem continued_envelope_cutoff {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 10 ^ 60) :
    0 < 1400-90/(7/10 : ℝ)-2*b-3/100 ∧
    1400-90/(7/10 : ℝ)-2*b-3/100 < 10000-90/(7/10 : ℝ) ∧
    Real.log ((10000-90/(7/10 : ℝ))/(1400-90/(7/10 : ℝ)-2*b-3/100))/(7/10) < 3 := by
  have he := continued_envelope_small hb
  have hd : 0 < 1400-90/(7/10 : ℝ)-2*b-3/100 := by linarith
  have hn : 0 < 10000-90/(7/10 : ℝ) := by norm_num
  have hden : 1400-90/(7/10 : ℝ)-2*b-3/100 < 10000-90/(7/10 : ℝ) := by
    linarith
  have hprod : (10000-90/(7/10 : ℝ))*Real.exp (-(21/10 : ℝ)) <
      1400-90/(7/10 : ℝ)-2*b-3/100 := by
    norm_num [continuedEnvelope] at he
    linarith
  have hcancel : Real.exp (-(21/10 : ℝ))*Real.exp (21/10 : ℝ) = 1 := by
    rw [←Real.exp_add]
    norm_num
  have hm := mul_lt_mul_of_pos_right hprod (Real.exp_pos (21/10 : ℝ))
  have hratio : (10000-90/(7/10 : ℝ))/(1400-90/(7/10 : ℝ)-2*b-3/100) <
      Real.exp (21/10 : ℝ) := by
    apply (div_lt_iff₀ hd).mpr
    nlinarith [hcancel]
  have hl := (Real.log_lt_iff_lt_exp (div_pos hn hd)).mpr hratio
  refine ⟨hd,hden,?_⟩
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 7/10)]
  linarith

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

theorem continued_D2_bound (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω)
    (hg : (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData.Good ω)
    (hp : ∀ t ∈ Icc (0 : ℝ) 3,
      ‖((pairedExperiment hν hlam G hG (pairedNoise hν hlam)
        (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData.globalData ω).state t -
          maskedExamState t‖ ≤ 1 / 1000 ∧
      ((pairedExperiment hν hlam G hG (pairedNoise hν hlam)
        (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData.globalData ω).pulse t =
          heldMode (some 2))
    (hn : ∀ t ∈ Icc (0 : ℝ) 3,
      |((pairedExperiment hν hlam G hG (pairedNoise hν hlam)
        (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData.globalData ω).driver
          t.toNNReal (.inl (0, 2))| ≤ 20 * pairedNoise hν hlam) :
    ((pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) true).data.toPhysicalBrownianData.globalData ω).W 3 0 2 ≤
        continuedEnvelope (20*pairedNoise hν hlam) := by
  let E := pairedExperiment hν hlam G hG (pairedNoise hν hlam)
    (paired_noise_positive hν hlam) true
  let Z := E.data.toPhysicalBrownianData.globalData ω
  let b := 20*pairedNoise hν hlam
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (paired_noise_positive hν hlam).le
  have hdata : Z.data = (exposureInstance hν hlam (pairedNoise hν hlam)).drift := rfl
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 3) :
      7/10 ≤ actualLoss Z 0 2 t ∧ actualForcing Z 0 2 t ≤ 90 := by
    have hi := paired_actual_input hν hlam G hG _ _ true ω hg ht.1
    have hz : Z.input t 0 = 0 := by rw [hi]; exact (paired_input_labels true t).1
    have hh := examination_D1 hν hlam (pairedNoise hν hlam) (Z.input t) (Z.pulse t)
      (Z.state t) hz (hp t ht).2 (Z.realPath t).property (hp t ht).1
    have heD : (exposureInstance hν hlam (pairedNoise hν hlam)).drift.drive
        (Z.input t 0) (Z.pulse t 0) (mindValue (Z.state t) 0) = 0 := hh.1
    constructor
    · simpa only [actualLoss,actualGain,actualPresence,hdata] using hh.2.1
    · simpa only [actualForcing,actualGain,actualPresence,hdata,heD] using hh.2.2
  obtain ⟨hμ,hF⟩ := actual_writer_integrable E.toNoise ω 0 2 (by norm_num : (0 : ℝ) ≤ 3)
  change IntervalIntegrable (actualLoss Z 0 2) volume 0 3 at hμ
  change IntervalIntegrable (actualForcing Z 0 2) volume 0 3 at hF
  have hw0 : Z.W 0 0 2 = 10000 := by
    change mindRelation (Z.state 0) 0 2 = 10000
    have hz : Z.state 0 = omissionStart := by
      rw [physicalGlobal_state_zero]
      rfl
    rw [hz]
    norm_num [omissionStart,exposureState,mindRelation]
  have hv := (variation_bounds (w0 := Z.W 0 0 2) (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) < 7/10) (actualLoss Z 0 2) (actualForcing Z 0 2) hμ hF).2
      (fun t ht ↦ (hc t ht).1) (fun t ht ↦ (hc t ht).2) (by norm_num : (0 : ℝ) ≤ 90)
  rw [hw0] at hv
  norm_num at hv
  let μ := actualLoss Z 0 2
  let ξ : ℝ → ℝ := fun t ↦ Z.driver t.toNNReal (.inl (0,2))
  have hξ : Continuous ξ :=
    (continuous_apply _).comp (Z.driver.continuous.comp continuous_real_toNNReal)
  have hnoise := damped_noise_bound (by norm_num : (0 : ℝ) ≤ 3) hμ
    (fun t ht ↦ (by linarith [(hc t ht).1] : 0 ≤ μ t)) hξ.continuousOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hn t ht)
  have heq : linkInnovation Z 0 2 3 =
      ξ 3-∫ t in (0 : ℝ)..3, (doseKernel μ 3 t*μ t) • ξ t := by
    unfold linkInnovation
    change Real.exp (-∫ u in (0 : ℝ)..3, μ u) *
      (Real.exp (∫ u in (0 : ℝ)..3, μ u)*ξ 3-
        ∫ t in (0 : ℝ)..3, Real.exp (∫ u in (0 : ℝ)..t, μ u)*μ t*ξ t) = _
    rw [mul_sub,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,
      ←intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [doseKernel,Real.exp_add,smul_eq_mul]
    ring
  have hinnov : |linkInnovation Z 0 2 3| ≤ 2*b := by
    rw [heq]
    rw [Real.norm_eq_abs] at hnoise
    have hr : 0 ≤ doseRetention μ 3 := (Real.exp_pos _).le
    nlinarith [mul_nonneg hr hb]
  have he := result_05_26_clause_2_hw2_actual_general E.toNoise ω 0 2
    (by norm_num : (0 : ℝ) ≤ 3)
  change Z.W 3 0 2 = Real.exp (-∫ u in (0 : ℝ)..3, μ u)*
    ((Z.W 0 0 2+∫ t in (0 : ℝ)..3, Real.exp (∫ u in (0 : ℝ)..t, μ u)*
      actualForcing Z 0 2 t)+(Real.exp (∫ u in (0 : ℝ)..3, μ u)*ξ 3-
        ∫ t in (0 : ℝ)..3, Real.exp (∫ u in (0 : ℝ)..t, μ u)*μ t*ξ t)) at he
  have he' : Z.W 3 0 2 = Real.exp (-∫ u in (0 : ℝ)..3, μ u)*
      (Z.W 0 0 2+∫ t in (0 : ℝ)..3, Real.exp (∫ u in (0 : ℝ)..t, μ u)*
        actualForcing Z 0 2 t)+linkInnovation Z 0 2 3 := by
    rw [he]
    dsimp only [linkInnovation,μ,ξ,PhysicalGlobalData.W,actualLoss,actualForcing]
    ring
  rw [hw0] at he'
  dsimp [continuedEnvelope]
  norm_num only at ⊢
  linarith [(abs_le.mp hinnov).2]

end
end MindFormal.OmissionTests.L84
