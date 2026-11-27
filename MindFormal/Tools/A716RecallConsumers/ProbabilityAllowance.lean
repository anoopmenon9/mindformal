/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A699Shared.CalibratedTransferFrom

/-! Probability endpoint allowances and the margins they protect. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory

/-- The two Brownian-length endpoints give the printed probability error.
The final minimum uses the fact that both probabilities are in [0,1]. -/
theorem probability_allowance {p pstar Flo Fhi ε : ℝ}
    (hp : p ∈ Icc 0 1) (hs : pstar ∈ Icc 0 1)
    (hlo : max 0 (Flo - ε) ≤ p) (hhi : p ≤ min 1 (Fhi + ε)) :
    |p - pstar| ≤ min 1 (ε + max (Fhi - pstar) (pstar - Flo)) := by
  apply le_min
  · exact abs_le.mpr ⟨by linarith [hp.1, hs.2], by linarith [hp.2, hs.1]⟩
  · apply abs_le.mpr
    constructor
    · have hh := (le_max_right 0 (Flo - ε)).trans hlo
      linarith [le_max_right (Fhi - pstar) (pstar - Flo)]
    · have hh := hhi.trans (min_le_right 1 (Fhi + ε))
      linarith [le_max_left (Fhi - pstar) (pstar - Flo)]

theorem protected_direction {p₁ p₂ r₁ r₂ Δ₁ Δ₂ : ℝ}
    (h₁ : |p₁ - r₁| ≤ Δ₁) (h₂ : |p₂ - r₂| ≤ Δ₂)
    (hgap : Δ₁ + Δ₂ < r₂ - r₁) : p₁ < p₂ := by
  have h₁' := (abs_le.mp h₁).2
  have h₂' := (abs_le.mp h₂).1
  linarith

theorem protected_criterion {p r Δ θ : ℝ} (h : |p - r| ≤ Δ)
    (hmargin : θ + Δ < r) : θ < p := by
  linarith [(abs_le.mp h).1]

theorem protected_failure {p r Δ θ : ℝ} (h : |p - r| ≤ Δ)
    (hmargin : r + Δ < θ) : p < θ := by
  linarith [(abs_le.mp h).2]

/-- The printed loading-error allocation attains its requested tail price.
This is a martingale tail allocation, with no independence premise. -/
theorem gaussian_tail_allocation {S H ε : ℝ} (hS : 0 < S) (hH : 0 < H)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    let b := S * Real.sqrt (2 * H * Real.log (2 / ε))
    0 < b ∧ 2 * Real.exp (-(b ^ 2) / (2 * S ^ 2 * H)) = ε := by
  dsimp only
  have hlog : 0 < Real.log (2 / ε) := Real.log_pos (by
    apply (one_lt_div hε).mpr
    linarith)
  have hrad : 0 ≤ 2 * H * Real.log (2 / ε) := by positivity
  constructor
  · positivity
  · have he : -((S * Real.sqrt (2 * H * Real.log (2 / ε))) ^ 2) /
        (2 * S ^ 2 * H) = -Real.log (2 / ε) := by
      rw [mul_pow, Real.sq_sqrt hrad]
      field_simp
    rw [he, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hε)]
    field_simp

end
end MindFormal.A716RecallConsumers
