import MindFormal.Equations.A881CalibratedScan.Boundaries

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open CompanionAttention

/-- R18 includes the entire self-load, reachable positive branch, finite
threshold and its equality/limiting boundaries. Finite-error native versions
pay the complete calibrated pool and original loading in the Run layer. -/
structure DistractorLaws : Prop where
  strict_slowdown : ∀ {σ z d g ν x b n₁ n₂ : ℝ},
    0 < σ → 0 < z → 0 < d → 1 ≤ n₁ → n₁ < n₂ → 0 < ν → x < b → 0 ≤ b →
    b < scanTarget σ z d g n₂ →
      referenceLatency ν (scanTarget σ z d g n₁) x b <
        referenceLatency ν (scanTarget σ z d g n₂) x b
  derivative : ∀ {σ z d g ν x b sizes : ℝ},
    0 < σ → 0 < z → 0 < d → 1 ≤ sizes → 0 < ν → x < b → 0 ≤ b →
    b < scanTarget σ z d g sizes →
      HasDerivAt (fun m ↦ referenceLatency ν (scanTarget σ z d g m) x b)
        (scanSlope σ z d g ν x b sizes) sizes ∧ 0 < scanSlope σ z d g ν x b sizes
  finite_threshold : ∀ {σ z d g ν x b sizes : ℝ},
    0 < σ → 0 ≤ z → 0 < d → 1 ≤ sizes → 0 < ν → x < b → 0 ≤ b → 0 < g + b →
      ((∃ t : ℝ, 0 ≤ t ∧ b ≤ referenceActivity ν (scanTarget σ z d g sizes) x t) ↔
        sizes - 1 < (z / (g + b) - σ - z) / d)
  equality_boundary : ∀ {σ z d g ν x b sizes : ℝ},
    0 < σ → 0 ≤ z → 0 < d → 1 ≤ sizes → 0 < ν → x < b → 0 ≤ b → 0 < g + b →
    sizes - 1 = (z / (g + b) - σ - z) / d →
      (∀ t : ℝ, 0 ≤ t → referenceActivity ν (scanTarget σ z d g sizes) x t < b) ∧
        Filter.Tendsto (referenceActivity ν (scanTarget σ z d g sizes) x) Filter.atTop (nhds b)
  no_hit : ∀ {σ z d g ν x b sizes : ℝ},
    0 < σ → 0 ≤ z → 0 < d → 1 ≤ sizes → 0 < ν → x < b → 0 ≤ b → 0 < g + b →
    (z / (g + b) - σ - z) / d ≤ sizes - 1 →
      ¬ ∃ t : ℝ, 0 ≤ t ∧ b ≤ referenceActivity ν (scanTarget σ z d g sizes) x t
  finite_slope : ∀ {σ z d g ν x b sizes ε : ℝ},
    0 < σ → 0 < z → 0 < d → 1 ≤ sizes → 0 < ν → x < b → 0 < ε →
    ε ≤ z / scanPool σ z d sizes - g - b →
      scanSlope σ z d g ν x b sizes ≤ z * d / (ν * σ ^ 2 * ε)
  unbounded_slope : ∀ {σ z d g ν x b : ℝ},
    0 < z → 0 < d → 0 < ν → x < b → 0 < g + b →
      Filter.Tendsto (fun ε ↦ scanSlope σ z d g ν x b (clearanceSize σ z d g b ε))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop

theorem calibrated_distractor_laws : DistractorLaws where
  strict_slowdown := scan_latency_slowdown
  derivative := reachable_derivative_positive
  finite_threshold := distractor_finite_hit_iff
  equality_boundary := at_threshold_only_approaches
  no_hit := beyond_threshold_no_hit
  finite_slope := scan_slope_bound
  unbounded_slope := scan_slope_at_boundary

end
end MindFormal.A881CalibratedScan
