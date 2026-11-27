import MindFormal.Tools.ScalarComparison
import MindFormal.Tools.SkorokhodShift
set_option linter.style.header false

/-! Time translation of the existing scalar reflected integral equation. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- Changing the forcing only outside the open integration interval preserves
the existing scalar equation. In particular a strict-past input's value at
the instant of an act does not change the equation after that act. -/
theorem ScalarDynamics.congr_forcing {H : ℝ} {hH : 0 ≤ H}
    {x w : C(HorizonTime H, ℝ)} {f g : ℝ → ℝ}
    (hx : ScalarDynamics hH x w f) (he : EqOn f g (Ioo 0 H)) :
    ScalarDynamics hH x w g := by
  have hi : IntervalIntegrable g volume 0 H :=
    hx.integrable.congr_uIoo (by simpa [uIoo_of_le hH] using he)
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨hi, ⟨k, hk0, hkm, hkf, fun t ↦ ?_⟩, hx.nonnegative⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le t.property.1
    (fun u hu ↦ he ⟨hu.1, hu.2.trans_le t.property.2⟩)]
  exact hke t

/-- Restart from any cut using the same paths and the original innovation's
increments. This adds no solution or run interface. -/
theorem ScalarDynamics.shift {H : ℝ} {hH : 0 ≤ H}
    {x w : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : ScalarDynamics hH x w f) (c : HorizonTime H) :
    ScalarDynamics (sub_nonneg.mpr c.property.2) (shiftPath c x) (shiftPath c w)
      (fun t ↦ f (c + t)) := by
  let hc := sub_nonneg.mpr c.property.2
  have hz : shiftTime c ⟨0, le_rfl, hc⟩ = c := by
    apply Subtype.ext
    exact add_zero _
  have hi : IntervalIntegrable f volume c H := hx.integrable.mono_set (by
    rw [uIcc_of_le c.property.2, uIcc_of_le hH]
    exact Icc_subset_Icc c.property.1 le_rfl)
  have his : IntervalIntegrable (fun t ↦ f (c + t)) volume 0 (H - c) := by
    simpa using hi.comp_add_left c
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨his, ⟨shiftPath c k - ContinuousMap.const _ (k c), ?_, ?_, ?_, ?_⟩,
    fun t ↦ hx.nonnegative (shiftTime c t)⟩
  · change k (shiftTime c _) - k c = 0
    rw [hz, sub_self]
  · intro a b hab
    apply sub_le_sub_right
    apply hkm
    change (c : ℝ) + a ≤ c + b
    linarith [show (a : ℝ) ≤ b from hab]
  · intro a b hab hp
    change k (shiftTime c a) - k c = k (shiftTime c b) - k c
    congr 1
    apply hkf _ _ (show shiftTime c a ≤ shiftTime c b from by
      change (c : ℝ) + a ≤ c + b
      linarith [show (a : ℝ) ≤ b from hab])
    intro t ht
    have ht' : (c : ℝ) + a ≤ t ∧ (t : ℝ) ≤ c + b := ht
    let v : HorizonTime (H - c) := ⟨t - c, by
      linarith [a.property.1, ht'.1], by linarith [t.property.2]⟩
    have hv : shiftTime c v = t := by
      apply Subtype.ext
      change (c : ℝ) + (t - c) = t
      ring
    have hvm : v ∈ Icc a b := by
      change (a : ℝ) ≤ (t : ℝ) - c ∧ (t : ℝ) - c ≤ b
      constructor <;> linarith [ht'.1, ht'.2]
    have hh := hp v hvm
    change 0 < x (shiftTime c v) at hh
    rwa [hv] at hh
  · intro t
    have h0 := hke c
    have ht := hke (shiftTime c t)
    have hic : IntervalIntegrable f volume 0 c := hx.integrable.mono_set (by
      rw [uIcc_of_le c.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl c.property.2)
    have hict : IntervalIntegrable f volume c ((c : ℝ) + t) :=
      hx.integrable.mono_set (by
        rw [uIcc_of_le (by linarith [t.property.1] : (c : ℝ) ≤ c + t),
          uIcc_of_le hH]
        exact Icc_subset_Icc c.property.1 (by linarith [t.property.2]))
    have he := intervalIntegral.integral_add_adjacent_intervals hic hict
    change x (shiftTime c t) = x (shiftTime c ⟨0, le_rfl, hc⟩) + _ +
      (w (shiftTime c t) - w (shiftTime c ⟨0, le_rfl, hc⟩)) +
      (k (shiftTime c t) - k c)
    rw [hz, intervalIntegral.integral_comp_add_left, add_zero]
    change x (shiftTime c t) = _ + (∫ u in (0 : ℝ)..((c : ℝ) + t), f u) + _ + _ at ht
    linarith

end
end MindFormal
