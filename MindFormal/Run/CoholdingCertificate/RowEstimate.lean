import MindFormal.Run.CoholdingCertificate.TwoModeVariation
set_option linter.style.header false

namespace MindFormal.CoholdingCertificate
noncomputable section
open Set MeasureTheory DeterministicBrownianShift

variable {D : Type*} [Fintype D]

/-- CT1 C4's complete Euclidean row estimate. Starting-row error is
carried once, the full forcing error is integrated once, and the entire
cumulative innovation costs three budgets. The identity is proved above
from the integral equation; it is not supplied as a certificate field. -/
theorem two_mode_row_estimate (S : Submodule ℝ (EuclideanSpace ℝ D))
    {H b : ℝ} (hH : 0 ≤ H) (w ξ F : ℝ → EuclideanSpace ℝ D) (μ ν : ℝ → ℝ)
    (w₀ : EuclideanSpace ℝ D) (hw : Continuous w) (hξ : Continuous ξ)
    (hF : Continuous F) (hμ : Continuous μ) (hν : Continuous ν)
    (hμ₀ : ∀ t ∈ Icc 0 H, 0 ≤ μ t) (hν₀ : ∀ t ∈ Icc 0 H, 0 ≤ ν t)
    (hb : ∀ t ∈ Icc 0 H, ‖ξ t‖ ≤ b)
    (heq : ∀ t ∈ Icc 0 H, w t = w₀ +
      (∫ s in (0 : ℝ)..t, F s - μ s • S.starProjection (w s) -
        ν s • Sᗮ.starProjection (w s)) + ξ t) :
    ‖w H‖ ≤ ‖w₀‖ + (∫ t in (0 : ℝ)..H, ‖F t‖) + 3 * b := by
  have hvar := two_mode_variation S hH w ξ F μ ν w₀ hw hξ hF hμ hν heq
  have hμI : IntervalIntegrable μ volume 0 H := hμ.intervalIntegrable 0 H
  have hνI : IntervalIntegrable ν volume 0 H := hν.intervalIntegrable 0 H
  have hstart := twoMode_contraction S (Real.exp_pos _).le
    (doseRetention_le_one hH hμ₀) (Real.exp_pos _).le
    (doseRetention_le_one hH hν₀) w₀
  have hforce := two_mode_forcing_bound S hH hμI hνI hμ₀ hν₀ hF.continuousOn
  have hnoise := two_mode_noise_bound S hH hμI hνI hμ₀ hν₀ hξ.continuousOn hb
  rw [hvar]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  exact add_le_add (add_le_add hstart hforce) hnoise

end
end MindFormal.CoholdingCertificate
