import MindFormal.Tools.ScalarComparison

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section

/-- With the same original innovation and start, a uniform target error
costs only that error, even when both paths meet the activity floor. -/
theorem shared_target_error {H ν a : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (x y w : C(HorizonTime H, ℝ)) (f g target reference : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hy : ScalarDynamics hH y w g)
    (hf : ∀ s : HorizonTime H, f s=ν*(target s-x s))
    (hg : ∀ s : HorizonTime H, g s=ν*(reference s-y s)) (ha : 0 ≤ a)
    (hstart : x ⟨0,le_rfl,hH⟩=y ⟨0,le_rfl,hH⟩)
    (t : HorizonTime H) (htarget : ∀ s, s ≤ t → |target s-reference s| ≤ a) :
    |x t-y t| ≤ a := by
  let ya := y+ContinuousMap.const _ a
  let xa := x+ContinuousMap.const _ a
  have hu : x t-ya t ≤ 0 := by
    have he := scalar_dissipative_upper_comparison hH x ya w w f g hx hy.integrable
      (fun s ↦ add_nonneg (hy.nonnegative s) ha) ?_ t
      (δ := 0) le_rfl ?_ ?_ ?_
    · simpa only [mul_zero] using he
    · obtain ⟨k,_,hm,_,he⟩ := hy.regulator
      refine ⟨k,hm,fun s ↦ ?_⟩
      change y s+a=y ⟨0,le_rfl,hH⟩+a+_+(w s-w ⟨0,le_rfl,hH⟩)+k s
      have hh := he s
      linarith
    · change x ⟨0,le_rfl,hH⟩-(y ⟨0,le_rfl,hH⟩+a) ≤ 0
      rw [hstart]
      linarith
    · intro s hs
      simp
    · intro s hs hxy
      rw [hf,hg]
      apply mul_le_mul_of_nonneg_left _ hν
      have he := (abs_le.mp (htarget s hs)).2
      change y s+a ≤ x s at hxy
      linarith
  have hl : y t-xa t ≤ 0 := by
    have he := scalar_dissipative_upper_comparison hH y xa w w g f hy hx.integrable
      (fun s ↦ add_nonneg (hx.nonnegative s) ha) ?_ t
      (δ := 0) le_rfl ?_ ?_ ?_
    · simpa only [mul_zero] using he
    · obtain ⟨k,_,hm,_,he⟩ := hx.regulator
      refine ⟨k,hm,fun s ↦ ?_⟩
      change x s+a=x ⟨0,le_rfl,hH⟩+a+_+(w s-w ⟨0,le_rfl,hH⟩)+k s
      have hh := he s
      linarith
    · change y ⟨0,le_rfl,hH⟩-(x ⟨0,le_rfl,hH⟩+a) ≤ 0
      rw [hstart]
      linarith
    · intro s hs
      simp
    · intro s hs hyx
      rw [hg,hf]
      apply mul_le_mul_of_nonneg_left _ hν
      have he := (abs_le.mp (htarget s hs)).1
      change x s+a ≤ y s at hyx
      linarith
  change x t-(y t+a) ≤ 0 at hu
  change y t-(x t+a) ≤ 0 at hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end MindFormal.A695LearningValue
