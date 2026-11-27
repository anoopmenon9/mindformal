import MindFormal.Tools.ScalarRestart
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Restriction of the existing reflected scalar equation to an arbitrary
closed window, with the same original driver increments. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

def windowTime {H : ℝ} (a L : ℝ) (ha : 0 ≤ a) (haL : a + L ≤ H) :
    C(HorizonTime L, HorizonTime H) :=
  ⟨fun t ↦ ⟨a + t, by linarith [t.property.1], by linarith [t.property.2]⟩, by fun_prop⟩

theorem scalar_window {H L : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L)
    (x w : C(HorizonTime H, ℝ)) (f : ℝ → ℝ) (hx : ScalarDynamics hH x w f)
    (a : ℝ) (ha : 0 ≤ a) (haL : a + L ≤ H) :
    ScalarDynamics hL (x.comp (windowTime a L ha haL))
      (w.comp (windowTime a L ha haL)) (fun t ↦ f (a + t)) := by
  let τ := windowTime a L ha haL
  let c : HorizonTime H := ⟨a, ha, by linarith⟩
  have hz : τ ⟨0, le_rfl, hL⟩ = c := Subtype.ext (add_zero a)
  have hi : IntervalIntegrable f volume a (a + L) := hx.integrable.mono_set (by
    rw [uIcc_of_le (by linarith : a ≤ a + L), uIcc_of_le hH]
    exact Icc_subset_Icc ha haL)
  have his : IntervalIntegrable (fun t ↦ f (a + t)) volume 0 L := by
    simpa only [sub_self, add_sub_cancel_left] using hi.comp_add_left a
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨his, ⟨k.comp τ - ContinuousMap.const _ (k c), ?_, ?_, ?_, ?_⟩,
    fun t ↦ hx.nonnegative (τ t)⟩
  · change k (τ _) - k c = 0
    rw [hz, sub_self]
  · intro s t hst
    apply sub_le_sub_right
    apply hkm
    change a + (s : ℝ) ≤ a + t
    exact add_le_add le_rfl (show (s : ℝ) ≤ t from hst)
  · intro s t hst hp
    change k (τ s) - k c = k (τ t) - k c
    congr 1
    apply hkf (τ s) (τ t) (by
      change a + (s : ℝ) ≤ a + t
      exact add_le_add le_rfl (show (s : ℝ) ≤ t from hst))
    intro u hu
    have hu' : a + (s : ℝ) ≤ u ∧ (u : ℝ) ≤ a + t := hu
    let v : HorizonTime L := ⟨u - a, by linarith [s.property.1],
      by linarith [t.property.2]⟩
    have hv : τ v = u := Subtype.ext (by change a + ((u : ℝ) - a) = u; ring)
    have hvm : v ∈ Icc s t := by
      change (s : ℝ) ≤ (u : ℝ) - a ∧ (u : ℝ) - a ≤ t
      constructor <;> linarith [hu'.1, hu'.2]
    have hh := hp v hvm
    change 0 < x (τ v) at hh
    rwa [hv] at hh
  · intro t
    have h0 := hke c
    have ht := hke (τ t)
    have hic : IntervalIntegrable f volume 0 a := hx.integrable.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl c.property.2)
    have hict : IntervalIntegrable f volume a (a + t) := hx.integrable.mono_set (by
      rw [uIcc_of_le (by linarith [t.property.1] : a ≤ a + t), uIcc_of_le hH]
      exact Icc_subset_Icc ha (by linarith [t.property.2]))
    have he := intervalIntegral.integral_add_adjacent_intervals hic hict
    change x (τ t) = x (τ ⟨0, le_rfl, hL⟩) + _ +
      (w (τ t) - w (τ ⟨0, le_rfl, hL⟩)) + (k (τ t) - k c)
    rw [hz, intervalIntegral.integral_comp_add_left, add_zero]
    change x (τ t) = x ⟨0, le_rfl, hH⟩ + (∫ u in (0 : ℝ)..(a + t), f u) +
      (w (τ t) - w ⟨0, le_rfl, hH⟩) + k (τ t) at ht
    linarith only [ht, h0, he]

end
end MindFormal.A617Settling
