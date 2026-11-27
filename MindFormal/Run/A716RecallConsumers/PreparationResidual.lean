/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.PreparationControls

/-! The printed activity residual and its variation/coarse bounds. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval

variable {C V Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

theorem activity_residual_bound (d : MindDriftData C n V Λ)
    (u : ℝ → C → ℝ) (r : ℝ → MindState C n V Λ)
    {H J : ℝ}
    (hx : ∀ t ∈ Icc 0 H, ∀ i, mindActivity (r t) i ∈ Icc 0 (1 - d.activity.g))
    (hj : ∀ t ∈ Icc 0 H, ∀ i,
      |mindActivity (r t) i - mindActivity (r 0) i| ≤ J)
    {t : ℝ} (ht : t ∈ Icc 0 H) (i : C) :
    |mindActivity (r t) i - mindActivity (r 0) i -
      ∫ s in (0 : ℝ)..t, assembledDrift d (u s) 0 (r s) (.inr (.inl i))| ≤
        J + d.activity.ν * H * (1 - d.activity.g) := by
  have hb : ∀ s ∈ Ι (0 : ℝ) t,
      ‖assembledDrift d (u s) 0 (r s) (.inr (.inl i))‖ ≤
        d.activity.ν * (1 - d.activity.g) := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    have hxs := hx s ⟨hs.1.le, hs.2.trans ht.2⟩ i
    have hT := assembledTarget_bounds d (u s) 0 (r s) i
    change ‖d.activity.ν * (_ - _)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos d.activity.ν_pos, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ d.activity.ν_pos.le
    exact abs_le.mpr ⟨by linarith [hT.1, hxs.2], by linarith [hT.2.le, hxs.1]⟩
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hi
  have hm : d.activity.ν * (1 - d.activity.g) * t ≤
      d.activity.ν * H * (1 - d.activity.g) := by
    have := mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg d.activity.ν_pos.le (sub_nonneg.mpr d.activity.g_lt_one.le))
    nlinarith
  have htri := norm_sub_le (mindActivity (r t) i - mindActivity (r 0) i)
    (∫ s in (0 : ℝ)..t, assembledDrift d (u s) 0 (r s) (.inr (.inl i)))
  simp only [Real.norm_eq_abs] at htri
  exact htri.trans (add_le_add (hj t ht i) (hi.trans hm))

end
end MindFormal.A716RecallConsumers
