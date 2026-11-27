import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Filter
open scoped Topology

/-- Original-row exponential prices vanish as a strictly positive loading
is chosen small. The parameterization never installs a zero-noise mind. -/
theorem small_noise_limit {b : ℝ} (hb : 0<b) :
    Tendsto (fun t : ℝ ↦ Real.exp (-b^2/(2*(1/t)^2))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ ↦ t*t) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_id
  have he : Tendsto (fun t : ℝ ↦ Real.exp (-(b^2/2)*(t*t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (ht.const_mul_atTop (by positivity : 0<b^2/2)))
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  congr 1
  field_simp

theorem choose_small_noise {b₁ b₂ cap ε c₁ c₂ : ℝ}
    (h₁ : 0<b₁) (h₂ : 0<b₂) (hcap : 0<cap) (hε : 0<ε) :
    ∃ σ : ℝ,0<σ ∧ σ ≤ cap ∧
      c₁*Real.exp (-b₁^2/(2*σ^2))+c₂*Real.exp (-b₂^2/(2*σ^2))<ε := by
  have he : Tendsto (fun t : ℝ ↦ c₁*Real.exp (-b₁^2/(2*(1/t)^2))+
      c₂*Real.exp (-b₂^2/(2*(1/t)^2))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((small_noise_limit h₁).const_mul c₁).add ((small_noise_limit h₂).const_mul c₂)
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (max 0 (1/cap))).and
    (he.eventually (Iio_mem_nhds hε))).exists
  have ht0 : 0<t := lt_of_le_of_lt (le_max_left _ _) ht
  have htc : 1/cap<t := lt_of_le_of_lt (le_max_right _ _) ht
  refine ⟨1/t,by positivity,?_,he⟩
  apply (div_le_iff₀ ht0).mpr
  have hh := (div_lt_iff₀ hcap).mp htc
  nlinarith

/-- Exponential forgetting beats the shrinking filtered-source scale at a
finite positive activity rate. -/
theorem choose_fast_rate {σ ε : ℝ} (_hσ : 0<σ) (hε : 0<ε) :
    ∃ ν : ℝ,20 ≤ ν ∧ (22/5)*ν*Real.exp (-ν)/σ<ε := by
  have he : Tendsto (fun t : ℝ ↦ (22/5)*t*Real.exp (-t)/σ) atTop (𝓝 0) := by
    have he0 : Tendsto (fun t : ℝ ↦ t*Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,one_mul,neg_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)
    simpa only [mul_zero] using
      (he0.const_mul ((22/5)/σ)).congr (fun t ↦ by ring)
  obtain ⟨ν,hν,he⟩ := ((eventually_ge_atTop (20 : ℝ)).and
    (he.eventually (Iio_mem_nhds hε))).exists
  exact ⟨ν,hν,he⟩

end
end MindFormal.A695LogicPaper.PrivatePaper
