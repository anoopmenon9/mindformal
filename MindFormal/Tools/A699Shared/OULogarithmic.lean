import MindFormal.Tools.A699Shared.OULogScaling
import MindFormal.Tools.A699Shared.GaussianMillsLog
import MindFormal.Tools.A699Shared.GaussianMillsTruncation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

/-- The target-equals-awareness mean has the printed logarithmic
coefficient with a bounded remainder, at every fixed initially unaware
nonnegative start. The bound follows from the exact zero-floor integral. -/
theorem ouMeanPotential_logarithmic_bound {ν α x : ℝ}
    (hν : 0 < ν) (hx : 0 ≤ x) (hxα : x < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ, 0 < q → 1 ≤ q * (α - x) →
      |ouMeanPotential ν q⁻¹ α α x - (1 / ν) * Real.log q| ≤ D := by
  obtain ⟨D, hD, hb⟩ := gaussianMills_log_bound hν
  refine ⟨2 * D + 1 / ν + |(1 / ν) * Real.log (α - x)|, by positivity, ?_⟩
  intro q hq hR
  have hα : 0 < α := hx.trans_lt hxα
  have hc := gaussianTail_integral_correction hν (mul_pos hq hα)
    (mul_nonneg hq.le (sub_pos.mpr hxα).le)
    (mul_le_mul_of_nonneg_left (sub_le_self α hx) hq.le)
  have he := hb (q * (α - x)) hR
  have hi : ouMeanPotential ν q⁻¹ α α x - (1 / ν) * Real.log q =
      2 * ((∫ u in (0 : ℝ)..q * (α - x), gaussianMills ν u) -
        (1 / (2 * ν)) * Real.log (q * (α - x))) -
      2 * (gaussianTail ν (q * α) *
        ∫ u in (0 : ℝ)..q * (α - x), Real.exp (ν * u ^ 2)) +
      (1 / ν) * Real.log (α - x) := by
    rw [ouMeanPotential_boundary_rescale hν α x q hq.ne',
      Real.log_mul hq.ne' (sub_pos.mpr hxα).ne']
    field_simp
    ring
  have hc' : 2 * (1 / (2 * ν)) = 1 / ν := by field_simp
  rw [hi]
  apply abs_le.mpr
  have ha := abs_le.mp he
  have hl := neg_abs_le ((1 / ν) * Real.log (α - x))
  have hu := le_abs_self ((1 / ν) * Real.log (α - x))
  constructor <;> nlinarith [hc.1, hc.2]

theorem ouMeanPotential_logarithmic_atTop {ν α x : ℝ}
    (hν : 0 < ν) (hx : 0 ≤ x) (hxα : x < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ q : ℝ in atTop,
      |ouMeanPotential ν q⁻¹ α α x - (1 / ν) * Real.log q| ≤ D := by
  obtain ⟨D, hD, hb⟩ := ouMeanPotential_logarithmic_bound hν hx hxα
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / (α - x))] with q hq hR
  exact hb q hq ((div_le_iff₀ (sub_pos.mpr hxα)).mp hR)

theorem ouMeanPotential_logarithmic {ν α x : ℝ}
    (hν : 0 < ν) (hx : 0 ≤ x) (hxα : x < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ χ : ℝ in 𝓝[>] 0,
      |ouMeanPotential ν χ α α x - (1 / ν) * Real.log (1 / χ)| ≤ D := by
  obtain ⟨D, hD, hb⟩ := ouMeanPotential_logarithmic_atTop hν hx hxα
  refine ⟨D, hD, ?_⟩
  have ht := tendsto_inv_nhdsGT_zero.eventually hb
  simpa only [inv_inv, one_div] using ht

end
end MindFormal.A699Shared
