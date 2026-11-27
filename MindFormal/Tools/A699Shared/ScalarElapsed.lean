import MindFormal.Tools.A699Shared.ScalarRestriction
import MindFormal.Tools.A699Shared.ScalarPrefix
import MindFormal.Tools.ScalarRestart
import MindFormal.Tools.ReflectedOU.Endpoint
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem scalar_driver_congr {H : ℝ} {hH : 0 ≤ H}
    {x w v : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : ScalarDynamics hH x w f)
    (he : ∀ t, v t - v ⟨0, le_rfl, hH⟩ = w t - w ⟨0, le_rfl, hH⟩) :
    ScalarDynamics hH x v f := by
  obtain ⟨k, hk, hm, hf, heq⟩ := hx.regulator
  exact ⟨hx.integrable, ⟨k, hk, hm, hf, fun t ↦ by rw [he]; exact heq t⟩, hx.nonnegative⟩

/-- Transport the actual global scalar equation to any finite elapsed
window, retaining its entering state and centering only its innovation. -/
theorem scalar_elapsed_dynamics (x w T : ℝ≥0 → ℝ) (hc : Continuous x)
    (hw : Continuous w) (ν : ℝ≥0)
    (hx : ∀ H : ℝ≥0, ScalarDynamics H.coe_nonneg (restrictScalar H x hc)
      (restrictScalar H w hw) (fun s ↦ ν * (T s.toNNReal - x s.toNNReal)))
    (c h : ℝ≥0) :
    ScalarDynamics h.coe_nonneg
      (restrictScalar h (fun t ↦ x (c + t)) (hc.comp (continuous_const.add continuous_id)))
      (restrictScalar h (fun t ↦ w (c + t) - w c)
        ((hw.comp (continuous_const.add continuous_id)).sub continuous_const))
      (fun s ↦ ν * (T (c + s.toNNReal) - x (c + s.toNNReal))) := by
  let a : HorizonTime ((c + h : ℝ≥0) : ℝ) := ⟨c, c.coe_nonneg,
    le_add_of_nonneg_right h.coe_nonneg⟩
  have hs := (hx (c + h)).shift a
  have hlen : (h : ℝ) ≤ (↑(c + h) : ℝ) - a := by simp [a]
  have hp := prefix_dynamics h.coe_nonneg hlen _ _ _ hs
  have hshift : ScalarDynamics h.coe_nonneg
      (restrictScalar h (fun t ↦ x (c + t)) (hc.comp (continuous_const.add continuous_id)))
      (restrictScalar h (fun t ↦ w (c + t)) (hw.comp (continuous_const.add continuous_id)))
      (fun s ↦ ν * (T ((c : ℝ) + s).toNNReal - x ((c : ℝ) + s).toNNReal)) := by
    convert hp using 1
    · ext t
      change x (c + t.val.toNNReal) = x ((c : ℝ) + t).toNNReal
      rw [Real.toNNReal_add c.coe_nonneg t.property.1, Real.toNNReal_coe]
    · ext t
      change w (c + t.val.toNNReal) = w ((c : ℝ) + t).toNNReal
      rw [Real.toNNReal_add c.coe_nonneg t.property.1, Real.toNNReal_coe]
  apply (scalar_driver_congr hshift (fun t ↦ by
    simp only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero, add_zero]
    ring)).congr_forcing
  intro s hs
  dsimp only
  rw [Real.toNNReal_add c.coe_nonneg hs.1.le, Real.toNNReal_coe]

/-- The zero-target, zero-start reflected comparison is below the
actual activity over every elapsed window with a nonnegative full target.
No assumption is made about the entering state beyond its proved floor. -/
theorem scalar_elapsed_zero_lower (x w T : ℝ≥0 → ℝ) (hc : Continuous x)
    (hw : Continuous w) (ν : ℝ≥0)
    (hx : ∀ H : ℝ≥0, ScalarDynamics H.coe_nonneg (restrictScalar H x hc)
      (restrictScalar H w hw) (fun s ↦ ν * (T s.toNNReal - x s.toNNReal)))
    (hT : ∀ t, 0 ≤ T t) (c h : ℝ≥0) :
    scalarOU h.coe_nonneg ν 0 0
      (restrictScalar h (fun t ↦ w (c + t) - w c)
        ((hw.comp (continuous_const.add continuous_id)).sub continuous_const))
      ⟨h, h.coe_nonneg, le_rfl⟩ ≤ x (c + h) := by
  have hs := scalar_elapsed_dynamics x w T hc hw ν hx c h
  have hr := scalarOU_dynamics h.coe_nonneg ν 0 (le_refl 0)
    (restrictScalar h (fun t ↦ w (c + t) - w c)
      ((hw.comp (continuous_const.add continuous_id)).sub continuous_const))
  have hp := scalar_same_innovation_order h.coe_nonneg _ _ _ _ _ hr hs
    ⟨h, h.coe_nonneg, le_rfl⟩ (by
      rw [scalarOU_initial h.coe_nonneg ν 0 (le_refl 0)]
      exact hs.nonnegative _) (by
        intro s _ hle
        simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
        apply mul_le_mul_of_nonneg_left _ ν.coe_nonneg
        change 0 - _ ≤ T (c + s.val.toNNReal) - x (c + s.val.toNNReal)
        exact sub_le_sub (hT _) hle)
  simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using hp

end
end MindFormal.A699Shared
