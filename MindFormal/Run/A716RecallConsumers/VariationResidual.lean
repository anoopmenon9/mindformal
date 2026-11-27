/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.PreparationResidual

/-! RC8 pays its own complete activity variation, including entry jumps. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory
open scoped Interval

variable {C V Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

theorem activity_residual_variation (d : MindDriftData C n V Λ)
    (u : ℝ → C → ℝ) (r : ℝ → MindState C n V Λ) {H X Vx : ℝ}
    (hx : ∀ t ∈ Icc 0 H, ∀ i, mindActivity (r t) i ∈ Icc 0 X)
    (hv : ∀ t ∈ Icc 0 H, ∀ i,
      |mindActivity (r t) i - mindActivity (r 0) i| ≤ Vx)
    {t : ℝ} (ht : t ∈ Icc 0 H) (i : C) :
    |mindActivity (r t) i - mindActivity (r 0) i -
      ∫ s in (0 : ℝ)..t, assembledDrift d (u s) 0 (r s) (.inr (.inl i))| ≤
      Vx + d.activity.ν * H * (1 - d.activity.g + X) := by
  have hX : 0 ≤ X := (hx t ht i).1.trans (hx t ht i).2
  have hb : ∀ s ∈ Ι (0 : ℝ) t,
      ‖assembledDrift d (u s) 0 (r s) (.inr (.inl i))‖ ≤
        d.activity.ν * (1 - d.activity.g + X) := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    have hxs := hx s ⟨hs.1.le, hs.2.trans ht.2⟩ i
    have hT := assembledTarget_bounds d (u s) 0 (r s) i
    change ‖d.activity.ν * (_ - _)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos d.activity.ν_pos, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ d.activity.ν_pos.le
    exact abs_le.mpr ⟨by linarith [d.activity.g_lt_one, hxs.2, hT.1],
      by linarith [hxs.1, hT.2.le]⟩
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hi
  have hm : d.activity.ν * (1 - d.activity.g + X) * t ≤
      d.activity.ν * H * (1 - d.activity.g + X) := by
    have hmul : 0 ≤ d.activity.ν * (1 - d.activity.g + X) :=
      mul_nonneg d.activity.ν_pos.le (by linarith [d.activity.g_lt_one])
    have hh := mul_le_mul_of_nonneg_left ht.2 hmul
    nlinarith
  have htri := norm_sub_le (mindActivity (r t) i - mindActivity (r 0) i)
    (∫ s in (0 : ℝ)..t, assembledDrift d (u s) 0 (r s) (.inr (.inl i)))
  simp only [Real.norm_eq_abs] at htri
  exact htri.trans (add_le_add (hv t ht i) (hi.trans hm))

end
end MindFormal.A716RecallConsumers
