import MindFormal.Tools.ScalarComparison
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Short-window bound for the actual reflected equation. A zero entering
activity, target at most one and centered innovation bounded by `b` imply
`x(t) ≤ ν*t + 2*b`. No bound on any writer or other state is needed. -/
theorem scalar_short_upper {H b : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (target : ℝ → ℝ)
    (hx : ScalarDynamics hH x w (fun s ↦ ν * (target s - x.IccExtend hH s)))
    (hx0 : x ⟨0, le_rfl, hH⟩ = 0) (hb : 0 ≤ b)
    (ht : ∀ s : HorizonTime H, target s ≤ 1)
    (hw : ∀ s : HorizonTime H, |w s - w ⟨0, le_rfl, hH⟩| ≤ b)
    (t : HorizonTime H) : x t ≤ ν * (t : ℝ) + 2 * b := by
  let y : C(HorizonTime H, ℝ) := ⟨fun s ↦ ν * (s : ℝ), by fun_prop⟩
  have h := scalar_dissipative_upper_comparison hH x y w 0 _ (fun _ ↦ (ν : ℝ))
    hx (intervalIntegrable_const) (fun s ↦ mul_nonneg ν.coe_nonneg s.property.1)
    (by
      refine ⟨0, fun _ _ _ ↦ le_rfl, ?_⟩
      intro s
      simp [y, intervalIntegral.integral_const, mul_comm])
    t hb (by simpa [y, hx0] using hb)
    (by intro s _; simpa only [ContinuousMap.zero_apply, sub_zero] using hw s)
    (by
      intro s _ _
      change (ν : ℝ) * (target s - Set.IccExtend hH x s) ≤ ν
      rw [Set.IccExtend_val]
      have hs := hx.nonnegative s
      have hh := ht s
      nlinarith [ν.coe_nonneg])
  change x t - ν * (t : ℝ) ≤ 2 * b at h
  linarith

end
end MindFormal.A699Shared
