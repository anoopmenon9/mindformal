import MindFormal.Tools.ScalarRestart
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

/-- A reflected path that stays strictly positive on the whole interval
has no floor push there. It lies below any ordinary integral solution with
the same innovation, larger start, and ordered drift at every potential
order reversal. The upper comparison may take negative values. Consumers
use this consequence of a proposed perpetual-survival event, not a supplied
pathwise comparison or an omitted physical regulator. -/
theorem positive_scalar_upper_order {H : ℝ} (hH : 0 ≤ H)
    (x y w : C(HorizonTime H, ℝ)) (f g : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hp : ∀ t, 0 < x t)
    (hg : IntervalIntegrable g volume 0 H)
    (hy : ∀ t, y t = y ⟨0, le_rfl, hH⟩ + (∫ s in (0 : ℝ)..(t : ℝ), g s) +
      (w t - w ⟨0, le_rfl, hH⟩))
    (hstart : x ⟨0, le_rfl, hH⟩ ≤ y ⟨0, le_rfl, hH⟩)
    (horder : ∀ s : HorizonTime H, y s ≤ x s → f s ≤ g s)
    (T : HorizonTime H) : x T ≤ y T := by
  obtain ⟨k, hk0, _, hkf, hke⟩ := hx.regulator
  have hk (t : HorizonTime H) : k t = 0 :=
    (hkf ⟨0, le_rfl, hH⟩ t t.property.1 (fun u _ ↦ hp u)).symm.trans hk0
  let d : C(HorizonTime H, ℝ) := x - y
  have hd0 : d ⟨0, le_rfl, hH⟩ ≤ 0 := sub_nonpos.mpr hstart
  by_contra hh
  have hT : 0 < d T := sub_pos.mpr (lt_of_not_ge hh)
  let c := d T / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hcT : c < d T := by dsimp [c]; linarith
  obtain ⟨s, hs, hds, hafter⟩ := scalar_last_contact hH d T (hd0.trans hc.le) hcT
  have hfs : IntervalIntegrable f volume 0 (s : ℝ) := hx.integrable.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le s.property.1]
    exact Icc_subset_Icc le_rfl s.property.2)
  have hft : IntervalIntegrable f volume (s : ℝ) (T : ℝ) := hx.integrable.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le (show (s : ℝ) ≤ T from hs)]
    exact Icc_subset_Icc s.property.1 T.property.2)
  have hgs : IntervalIntegrable g volume 0 (s : ℝ) := hg.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le s.property.1]
    exact Icc_subset_Icc le_rfl s.property.2)
  have hgt : IntervalIntegrable g volume (s : ℝ) (T : ℝ) := hg.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le (show (s : ℝ) ≤ T from hs)]
    exact Icc_subset_Icc s.property.1 T.property.2)
  have hint : (∫ u in (s : ℝ)..(T : ℝ), f u) ≤ ∫ u in (s : ℝ)..(T : ℝ), g u := by
    apply intervalIntegral.integral_mono_on hs hft hgt
    intro u hu
    let v : HorizonTime H := ⟨u, s.property.1.trans hu.1, hu.2.trans T.property.2⟩
    have hh := hafter v hu
    apply horder v
    change c ≤ x v - y v at hh
    linarith
  have hfi := intervalIntegral.integral_add_adjacent_intervals hfs hft
  have hgi := intervalIntegral.integral_add_adjacent_intervals hgs hgt
  have hxs := hke s
  have hxT := hke T
  rw [hk] at hxs hxT
  have hys := hy s
  have hyT := hy T
  change x s - y s = c at hds
  change c < x T - y T at hcT
  linarith

end
end MindFormal.A699Shared
