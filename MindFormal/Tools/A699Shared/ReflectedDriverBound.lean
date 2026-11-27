import MindFormal.Tools.A699Shared.ReflectedBrownianPath
import MindFormal.Tools.A699Shared.HeldGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set
open scoped NNReal

/-- The zero-floor solution leaves a nonnegative continuous driver from
zero unchanged. No differentiability or finite variation is needed. -/
theorem reflected_nonnegative_driver (w : ℝ≥0 → ℝ) (hc : Continuous w)
    (h0 : w 0 = 0) (hp : ∀ t, 0 ≤ w t) (t : ℝ≥0) :
    reflectedBrownianPath 0 w hc t = w t := by
  let x := restrictScalar t w hc
  have hdyn : ScalarDynamics t.coe_nonneg x x (fun _ ↦ 0) := by
    refine ⟨intervalIntegrable_const, ⟨0, rfl, fun _ _ _ ↦ le_rfl,
      fun _ _ _ _ ↦ rfl, ?_⟩, fun s ↦ hp _⟩
    intro s
    simp only [intervalIntegral.integral_zero, ContinuousMap.zero_apply]
    ring
  have hx0 : x ⟨0, le_rfl, t.coe_nonneg⟩ = 0 := by
    simpa only [x, restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero] using h0
  have he := held_scalar_eq t.coe_nonneg 0 0 (le_refl 0) x x
    (by simpa only [NNReal.coe_zero, zero_mul] using hdyn) hx0
  change scalarOU t.coe_nonneg 0 0 0 x ⟨t, t.coe_nonneg, le_rfl⟩ = w t
  rw [← he]
  simp only [x, restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe]

/-- Uniform stability of the constructed reflected Brownian path under
centered changes of its original driver. The factor two includes the
minimal floor push and requires no positive-distance floor assumption. -/
theorem reflected_driver_bound {z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ)
    (w v : ℝ≥0 → ℝ) (hw : Continuous w) (hv : Continuous v) (H : ℝ≥0)
    (he : ∀ t ≤ H, |(w t - w 0) - (v t - v 0)| ≤ δ)
    (t : ℝ≥0) (ht : t ≤ H) :
    |reflectedBrownianPath z w hw t - reflectedBrownianPath z v hv t| ≤ 2 * δ := by
  unfold reflectedBrownianPath
  rw [globalScalar_on_horizon 0 0 hz w hw H t ht,
    globalScalar_on_horizon 0 0 hz v hv H t ht]
  apply held_driver_bound H.coe_nonneg 0 0 hz hδ _ _ _ ⟨t, t.coe_nonneg, ht⟩
  intro s
  have hst : s.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.2 s.property.2
  simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero] using he _ hst

/-- A tube around a nonnegative ramp produces a tube around that same
physical reflected path. Used for strict level comparisons and a uniform
positive passage floor, without assumed transition densities. -/
theorem reflected_ramp_bound {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (H : ℝ≥0)
    (he : ∀ t ≤ H, |w t - w 0 - q * t| ≤ δ)
    (t : ℝ≥0) (ht : t ≤ H) :
    |reflectedBrownianPath 0 w hw t - q * t| ≤ 2 * δ := by
  let v : ℝ≥0 → ℝ := fun t ↦ q * t
  have hv : Continuous v := continuous_const.mul NNReal.continuous_coe
  have hb := reflected_driver_bound (le_refl (0 : ℝ)) hδ w v hw hv H
    (fun t ht ↦ by simpa only [v, NNReal.coe_zero, mul_zero, sub_zero] using he t ht) t ht
  rwa [reflected_nonnegative_driver v hv (by simp [v]) (fun s ↦ by dsimp [v]; positivity)] at hb

end
end MindFormal.A699Shared
