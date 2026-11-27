import MindFormal.Tools.A699Shared.ScalarPrefix
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Absorbing a complete integrable target into the continuous driver
leaves the same physical path and minimal floor regulator. -/
theorem remove_target_dynamics {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w v : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H)
    (hx : ScalarDynamics hH x w (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hv : ∀ t, v t - v ⟨0, le_rfl, hH⟩ = w t - w ⟨0, le_rfl, hH⟩ +
      ∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * T s) :
    ScalarDynamics hH x v (fun s ↦ ν * (0 - x.IccExtend hH s)) := by
  have hg : Continuous (fun s : ℝ ↦ (ν : ℝ) * (0 - x.IccExtend hH s)) := by fun_prop
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨hg.intervalIntegrable _ _, ⟨k, hk0, hkm, hkf, ?_⟩, hx.nonnegative⟩
  intro t
  have hTt := hT.mono_set (show uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 H by
    simpa only [uIcc_of_le hH, uIcc_of_le t.property.1] using
      Icc_subset_Icc le_rfl t.property.2)
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (T s - x.IccExtend hH s)) =
      (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * T s) +
      ∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (0 - x.IccExtend hH s) := by
    rw [← intervalIntegral.integral_add (hTt.const_mul _) (hg.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [hv]
  have he := hke t
  rw [hi] at he
  linarith

/-- Removing the actual target identifies the full zero-start reflected
path with the constructed zero-target OU solver. All floor terms survive;
no assertion about its law is assumed. -/
theorem removed_target_eq {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w v : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H)
    (hx : ScalarDynamics hH x w (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hx0 : x ⟨0, le_rfl, hH⟩ = 0)
    (hv : ∀ t, v t - v ⟨0, le_rfl, hH⟩ = w t - w ⟨0, le_rfl, hH⟩ +
      ∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * T s) :
    x = scalarOU hH ν 0 0 v := by
  have hx' := remove_target_dynamics hH ν x w v T hT hx hv
  have hy := scalarOU_dynamics hH ν 0 (le_refl 0) v
  ext t
  apply le_antisymm
  · apply scalar_same_innovation_order hH x _ v _ _ hx' hy t
      (by rw [hx0, scalarOU_initial _ ν 0 (le_refl 0)])
    intro s _ hs
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs 0) ν.coe_nonneg
  · apply scalar_same_innovation_order hH _ x v _ _ hy hx' t
      (by rw [hx0, scalarOU_initial _ ν 0 (le_refl 0)])
    intro s _ hs
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs 0) ν.coe_nonneg

end
end MindFormal.A699Shared
