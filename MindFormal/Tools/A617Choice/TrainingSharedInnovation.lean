import MindFormal.Tools.ScalarComparison

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set MeasureTheory

/-- RT1.15's comparison keeps the same original additive innovation.
Unequal entering states and target errors cost only their stated sum;
neither the innovation nor the minimal physical floor is discarded. -/
theorem same_innovation_error {H ν d0 e : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (x y w : C(HorizonTime H, ℝ)) (f g target reference : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hy : ScalarDynamics hH y w g)
    (hf : ∀ s : HorizonTime H, f s = ν * (target s - x s))
    (hg : ∀ s : HorizonTime H, g s = ν * (reference s - y s))
    (hd : 0 ≤ d0) (he : 0 ≤ e)
    (hstart : |x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩| ≤ d0)
    (t : HorizonTime H)
    (htarget : ∀ s, s ≤ t → |target s - reference s| ≤ e) :
    |x t - y t| ≤ d0 + e := by
  let B := d0 + e
  have hB : 0 ≤ B := add_nonneg hd he
  let ya := y + ContinuousMap.const _ B
  let xa := x + ContinuousMap.const _ B
  have upper : x t - ya t ≤ 2 * (0 : ℝ) := by
    apply scalar_dissipative_upper_comparison hH x ya w w f g hx hy.integrable
      (fun s ↦ add_nonneg (hy.nonnegative s) hB) ?_ t le_rfl ?_ ?_ ?_
    · obtain ⟨k, _, hm, _, hk⟩ := hy.regulator
      refine ⟨k, hm, ?_⟩
      intro s
      change y s + B = y ⟨0, le_rfl, hH⟩ + B + _ + (w s - w ⟨0, le_rfl, hH⟩) + k s
      linarith [hk s]
    · change x ⟨0, le_rfl, hH⟩ - (y ⟨0, le_rfl, hH⟩ + B) ≤ 0
      linarith [(abs_le.mp hstart).2]
    · intro s hs
      simp
    · intro s hs hxy
      rw [hf, hg]
      apply mul_le_mul_of_nonneg_left _ hν
      change y s + B ≤ x s at hxy
      linarith [(abs_le.mp (htarget s hs)).2]
  have lower : y t - xa t ≤ 2 * (0 : ℝ) := by
    apply scalar_dissipative_upper_comparison hH y xa w w g f hy hx.integrable
      (fun s ↦ add_nonneg (hx.nonnegative s) hB) ?_ t le_rfl ?_ ?_ ?_
    · obtain ⟨k, _, hm, _, hk⟩ := hx.regulator
      refine ⟨k, hm, ?_⟩
      intro s
      change x s + B = x ⟨0, le_rfl, hH⟩ + B + _ + (w s - w ⟨0, le_rfl, hH⟩) + k s
      linarith [hk s]
    · change y ⟨0, le_rfl, hH⟩ - (x ⟨0, le_rfl, hH⟩ + B) ≤ 0
      linarith [(abs_le.mp hstart).1]
    · intro s hs
      simp
    · intro s hs hyx
      rw [hg, hf]
      apply mul_le_mul_of_nonneg_left _ hν
      change x s + B ≤ y s at hyx
      linarith [(abs_le.mp (htarget s hs)).1]
  change x t - (y t + B) ≤ 2 * (0 : ℝ) at upper
  change y t - (x t + B) ≤ 2 * (0 : ℝ) at lower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end MindFormal.A617Choice.Training
