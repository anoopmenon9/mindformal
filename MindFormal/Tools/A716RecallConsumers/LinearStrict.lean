/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.LinearFlow

/-! Strict positivity of a forced scalar linear equation. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory

theorem linear_pos_of_derivative {a f y : ℝ → ℝ} (ha : Continuous a)
    {t : ℝ} (ht : 0 < t) (hy : ContinuousOn y (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt y (f s - a s * y s) s)
    (h0 : 0 ≤ y 0) (hf : ∀ s ∈ Ioo 0 t, 0 < f s) : 0 < y t := by
  let z := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, a u) * y s
  have hE : Continuous (fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, a u)) :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.mpr
      fun s ↦ (integral_derivative ha s).continuousAt)
  have hz : ∀ s ∈ Icc 0 t, HasDerivAt z
      (Real.exp (∫ u in (0 : ℝ)..s, a u) * f s) s := by
    intro s hs
    convert ((integral_derivative ha s).exp).mul (hd s hs) using 1; ring
  have hm : StrictMonoOn z (Icc 0 t) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hE.continuousOn.mul hy) (by
      intro s hs
      rw [(hz s (interior_subset hs)).deriv]
      rw [interior_Icc] at hs
      exact mul_pos (Real.exp_pos _) (hf s hs))
  have hzt := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have hz0 : z 0 = y 0 := by simp [z]
  rw [hz0] at hzt
  have hn : 0 < z t := h0.trans_lt hzt
  dsimp [z] at hn
  nlinarith [Real.exp_pos (∫ u in (0 : ℝ)..t, a u)]

end
end MindFormal.A716RecallConsumers
