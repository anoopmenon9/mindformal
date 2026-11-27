import MindFormal.Tools.A617Judgment.EpisodeTrainingScale
set_option linter.style.header false

/-! Finite scalar choices for the balanced calibration hierarchy.
The choices precede a query and charge a fixed cardinal unit. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Filter Set
open scoped Topology

theorem finite_background_rate {a b n ε : ℝ} (hε : 0 < ε) :
    ∃ rate : ℝ, 0 < rate ∧ a*b/(n*rate*(rate+a+b)) < ε := by
  have hlin : Tendsto (fun r : ℝ ↦ r+a+b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop (B-a-b)] with r hr
    linarith
  have ht : Tendsto (fun r : ℝ ↦ a*b/(n*r*(r+a+b))) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.const_mul (a*b/n)).mul
      (tendsto_inv_atTop_zero.comp hlin)
    simpa only [Function.comp_def,mul_zero,div_eq_mul_inv,mul_inv_rev,
      mul_assoc,mul_left_comm,mul_comm] using hh
  exact ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists

def feedbackPrice (N : ℕ) (c σ : ℝ) : ℝ :=
  (32/c)*((N : ℝ)+4*((N : ℝ)+1)^2/(1-2*((N : ℝ)+1)/σ))/σ

theorem feedbackPrice_tendsto (N : ℕ) (c : ℝ) :
    Tendsto (feedbackPrice N c) atTop (𝓝 0) := by
  have hL : Tendsto (fun σ : ℝ ↦ 2*((N : ℝ)+1)/σ) atTop (𝓝 0) := by
    simpa only [mul_zero,div_eq_mul_inv] using
      tendsto_inv_atTop_zero.const_mul (2*((N : ℝ)+1))
  have hden : Tendsto (fun σ : ℝ ↦ 1-2*((N : ℝ)+1)/σ) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hL
  have hrec := (tendsto_const_nhds (x := 4*((N : ℝ)+1)^2)).div hden (by norm_num)
  have hnum := (tendsto_const_nhds (x := (N : ℝ))).add hrec
  change Tendsto (fun σ : ℝ ↦ (32/c)*((N : ℝ)+
    4*((N : ℝ)+1)^2/(1-2*((N : ℝ)+1)/σ))/σ) atTop (𝓝 0)
  simpa only [Pi.div_apply,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv,mul_zero] using
    (hnum.const_mul (32/c)).mul tendsto_inv_atTop_zero

theorem finite_feedback_pool (N : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ 8*((N : ℝ)+1) < σ ∧ feedbackPrice N c σ < ε := by
  obtain ⟨σ,hσ,hp⟩ := ((eventually_gt_atTop (max 0 (8*((N : ℝ)+1)))).and
    ((feedbackPrice_tendsto N c).eventually (gt_mem_nhds hε))).exists
  exact ⟨σ,(le_max_left _ _).trans_lt hσ,(le_max_right _ _).trans_lt hσ,hp⟩

def smallCalibrationPrice (N : ℕ) (c σ u : ℝ) : ℝ :=
  4*u/c+(32*σ/c)*(21*u+12*(N : ℝ)*((N : ℝ)+1)*u/σ)

theorem finite_calibration_tolerance (N : ℕ) (c σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u < 1/8 ∧ smallCalibrationPrice N c σ u < ε := by
  have hc : ContinuousAt (smallCalibrationPrice N c σ) 0 := by
    unfold smallCalibrationPrice
    fun_prop
  have hz : smallCalibrationPrice N c σ 0 = 0 := by simp [smallCalibrationPrice]
  have hp : ∀ᶠ u in 𝓝[>] (0 : ℝ), smallCalibrationPrice N c σ u < ε :=
    (hc.eventually (Iio_mem_nhds (by rwa [hz]))).filter_mono nhdsWithin_le_nhds
  have hs0 : ∀ᶠ u in 𝓝 (0 : ℝ), u < 1/8 := Iio_mem_nhds (by norm_num)
  have hs := hs0.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  exact (hpos.and (hs.and hp)).exists

theorem finite_settling_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ ν : ℝ, 0 < ν → ν⁻¹ < r → Real.exp (-ν/2) < ε := by
  let B := 2*(|Real.log ε|+1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B⁻¹,inv_pos.mpr hB,?_⟩
  intro ν hν hr
  have hh : B < ν := (inv_lt_inv₀ hν hB).mp hr
  have hl : -ν/2 < Real.log ε := by
    dsimp only [B] at hh
    linarith [neg_abs_le (Real.log ε)]
  rw [← Real.exp_log hε]
  exact Real.exp_lt_exp.mpr hl

end
end MindFormal.A617Judgment.Episodes
