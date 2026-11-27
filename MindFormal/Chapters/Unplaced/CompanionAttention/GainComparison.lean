/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.ConstantGain
import MindTag

/-! The explicitly constant-coefficient comparison boundary in 04.30. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory

/-- 04.30.3 (S5). On the printed comparison only, a>0 and b collect
both structural terms and are held fixed. The two continuous scalar paths
start from the same w₀ and satisfy the integral form of dw=m(b-aw)dt.
The gains are interval-integrable and their accumulated values are
strictly ordered. At every nonnegative comparison horizon H the exact
solution, exact difference, and all three directions relative to b/a
hold. Innovation is omitted solely in this comparison, as in the source;
the statement does not freeze a writer in a live admitted experiment. -/
@[clause "04.30" 3]
theorem result_04_30_3 {H a b w₀ : ℝ} (hH : 0 ≤ H) (ha : 0 < a)
    (mH mL wH wL : ℝ → ℝ)
    (hmH : IntervalIntegrable mH volume 0 H) (hmL : IntervalIntegrable mL volume 0 H)
    (hwH : Continuous wH) (hwL : Continuous wL)
    (heH : ∀ t ∈ Icc 0 H, wH t = w₀ + ∫ s in (0 : ℝ)..t, mH s * (b - a * wH s))
    (heL : ∀ t ∈ Icc 0 H, wL t = w₀ + ∫ s in (0 : ℝ)..t, mL s * (b - a * wL s))
    (hΛ : (∫ s in (0 : ℝ)..H, mL s) < ∫ s in (0 : ℝ)..H, mH s) :
    wH H = b / a + (w₀ - b / a) * Real.exp (-a * ∫ s in (0 : ℝ)..H, mH s) ∧
    wL H = b / a + (w₀ - b / a) * Real.exp (-a * ∫ s in (0 : ℝ)..H, mL s) ∧
    wH H - wL H = (b / a - w₀) *
      (Real.exp (-a * ∫ s in (0 : ℝ)..H, mL s) -
        Real.exp (-a * ∫ s in (0 : ℝ)..H, mH s)) ∧
    (wL H < wH H ↔ w₀ < b / a) ∧ (wH H = wL H ↔ w₀ = b / a) ∧
    (wH H < wL H ↔ b / a < w₀) := by
  have hH' := constant_gain_solution hH ha.ne' mH wH hmH hwH heH
  have hL' := constant_gain_solution hH ha.ne' mL wL hmL hwL heL
  refine ⟨hH', hL', ?_⟩
  rw [hH', hL']
  exact constant_gain_difference ha hΛ

end
end MindFormal.CompanionAttention
