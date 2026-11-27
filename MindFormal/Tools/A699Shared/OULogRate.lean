import MindFormal.Tools.A699Shared.OULogarithmic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Filter
open scoped Topology

theorem logarithmic_growth_zero_rate (f : ℝ → ℝ) {C D : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ q : ℝ in atTop, |f q - C * Real.log q| ≤ D) :
    Tendsto (fun q : ℝ ↦ q⁻¹ ^ 2 * Real.log (f q)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun q : ℝ ↦ Real.log q / q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hconst : Tendsto (fun q : ℝ ↦ D / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun q : ℝ ↦ (C * Real.log q + D) / q) atTop (𝓝 0) := by
    convert (hlog.const_mul C).add hconst using 1
    · funext q
      ring
    · simp only [mul_zero, add_zero]
  have he : ∀ᶠ q : ℝ in atTop, 1 ≤ f q ∧ f q ≤ q := by
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop ((D + 1) / C),
      hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq hqp hl hu
    have hbq := abs_le.mp hq
    have hlow := (div_le_iff₀ hC).mp hl
    have hupp := (div_lt_iff₀ hqp).mp hu
    constructor <;> nlinarith
  have ht : Tendsto (fun q : ℝ ↦ Real.log q / q ^ 2) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [he] with q hq
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hq.1)
  · filter_upwards [he] with q hq
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hq.1) hq.2)
      (sq_nonneg q⁻¹)
    simpa only [inv_pow, div_eq_mul_inv, mul_comm] using hh

/-- SI7's boundary has exponential coefficient zero, deduced from its
proved logarithmic remainder and eventual positive mean. -/
theorem ouMeanPotential_boundary_exponential_rate {ν α x : ℝ}
    (hν : 0 < ν) (hx : 0 ≤ x) (hxα : x < α) :
    Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log (ouMeanPotential ν χ α α x))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, _, hb⟩ := ouMeanPotential_logarithmic_atTop hν hx hxα
  have ht := logarithmic_growth_zero_rate (fun q ↦ ouMeanPotential ν q⁻¹ α α x)
    (one_div_pos.mpr hν) hb
  simpa only [Function.comp_def, inv_inv] using ht.comp tendsto_inv_nhdsGT_zero

end
end MindFormal.A699Shared
