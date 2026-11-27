import MindFormal.Tools.DampedHistory
import MindFormal.Tools.A641Awareness.ReflectionAllowance

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory

/-- Variation of constants for the actual scalar equation, retaining the
minimal floor regulator and the complete continuous innovation separately. -/
theorem accumulated_scalar {H ν : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x w : C(HorizonTime H, ℝ)) (T f : ℝ → ℝ)
    (hd : ScalarDynamics hH x w f)
    (hf : ∀ t : HorizonTime H, f t = ν * (T t - x t))
    (hw : w ⟨0, le_rfl, hH⟩ = 0) :
    ∃ k : C(HorizonTime H, ℝ), k ⟨0, le_rfl, hH⟩ = 0 ∧ Monotone k ∧
      (∀ a b, a ≤ b → (∀ t ∈ Icc a b, 0 < x t) → k a = k b) ∧
      ∀ t : HorizonTime H, x t =
        expConv ν (x ⟨0, le_rfl, hH⟩)
          (fun s ↦ T s - (w.IccExtend hH s + k.IccExtend hH s)) t + w t + k t := by
  obtain ⟨k, hk0, hkm, hkf, he⟩ := hd.regulator
  have hT := A641Awareness.scalar_target_integrable hH x w T f hd hν.ne' hf
  refine ⟨k, hk0, hkm, hkf, fun t ↦ ?_⟩
  have hs := damped_history_from_origin hν t.property.1
    (x.IccExtend hH) (fun s ↦ w.IccExtend hH s + k.IccExtend hH s) T
    (x.IccExtend hH).continuous.continuousOn
    ((w.IccExtend hH).continuous.add (k.IccExtend hH).continuous).continuousOn
    (by simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hH _
      (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl, hH⟩), hw, hk0, add_zero])
    (hT.mono_set (by
      rw [uIcc_of_le t.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2)) ?_
  · simpa only [ContinuousMap.coe_IccExtend, Set.IccExtend_val,
      Set.IccExtend_of_mem hH _ (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl, hH⟩),
      add_assoc] using hs
  · intro s hs
    let sH : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
    have hi : (∫ u in (0 : ℝ)..s, f u) =
        ∫ u in (0 : ℝ)..s, ν * (T u - x.IccExtend hH u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hs.1] at hu
      have huH : u ∈ Icc 0 H := ⟨hu.1, hu.2.trans (hs.2.trans t.property.2)⟩
      simpa only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hH x huH] using
        hf ⟨u, huH⟩
    have hh := he sH
    change x sH = x ⟨0, le_rfl, hH⟩ + (∫ u in (0 : ℝ)..s, f u) +
      (w sH - w ⟨0, le_rfl, hH⟩) + k sH at hh
    rw [hi, hw, sub_zero] at hh
    simpa only [ContinuousMap.coe_IccExtend,
      Set.IccExtend_of_mem hH _ (show s ∈ Icc 0 H from sH.property),
      Set.IccExtend_of_mem hH _ (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl, hH⟩),
      add_assoc] using hh

end
end MindFormal.A695GamesRoles
