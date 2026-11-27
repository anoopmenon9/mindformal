import MindFormal.Equations.A881CalibratedScan.Calibration

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open CompanionAttention

/-- Exact R17 laws. Every comparison uses the same start, level and rate;
the native finite-error certificate is supplied separately below the Run
layer. No claim about arbitrary uncalibrated native latency is made. -/
structure PopoutLaws : Prop where
  finite_hit : ∀ {ν a x b : ℝ}, 0 < ν → x < b →
    ((∃ t : ℝ, 0 ≤ t ∧ b ≤ referenceActivity ν a x t) ↔ b < a)
  first_root : ∀ {ν a x b : ℝ}, 0 < ν → x < b → b < a →
    0 < referenceLatency ν a x b ∧ referenceActivity ν a x (referenceLatency ν a x b) = b ∧
      ∀ t, t < referenceLatency ν a x b → referenceActivity ν a x t < b
  formula : ∀ ν a x b : ℝ,
    referenceLatency ν a x b = ν⁻¹ * Real.log ((a - x) / (a - b))
  flatness : ∀ (I : Type) (a : I → ℝ) (n₀ : I) {ν x b : ℝ},
    0 < ν → x < b → (∀ n, b < a n) →
      ((∀ n, referenceLatency ν (a n) x b = referenceLatency ν (a n₀) x b) ↔
        ∀ n, a n = a n₀)
  fixed_support : ∀ {σ z d g ν x b n₁ n₂ : ℝ},
    0 < σ → 0 < z → 0 ≤ d → 1 ≤ n₁ → n₁ < n₂ → 0 < ν → x < b → 0 ≤ b →
    b < scanTarget σ z d g n₂ →
      (referenceLatency ν (scanTarget σ z d g n₁) x b =
        referenceLatency ν (scanTarget σ z d g n₂) x b ↔ d = 0)
  constant_share : ∀ {σ z d sizes c : ℝ}, c < 1 → 0 < scanPool σ z d sizes →
    (z / scanPool σ z d sizes = c ↔ z = c * (σ + (sizes - 1) * d) / (1 - c))
  report_offset : ∀ {t₁ t₂ δ : ℝ}, t₁ + δ = t₂ + δ ↔ t₁ = t₂

theorem calibrated_popout_laws : PopoutLaws where
  finite_hit := held_finite_hit_iff
  first_root := held_first_root
  formula := fun _ _ _ _ ↦ by simp only [referenceLatency, div_eq_mul_inv, mul_comm]
  flatness := by
    intro I a n₀ ν x b hν hx ha
    exact held_flatness_iff a n₀ hν hx ha
  fixed_support := fixed_support_flat_iff
  constant_share := constant_share_calibration
  report_offset := by intro t₁ t₂ δ; constructor <;> intro h <;> linarith

end
end MindFormal.A881CalibratedScan
