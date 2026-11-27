import MindFormal.Tools.GivenCompleteHistory.Time

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure measurableEmbedding_nnrealCoe)

theorem integral_time_eq (f : ℝ≥0 → ℝ) (H : ℝ≥0) :
    (∫ s in Ioc 0 H, f s ∂timeMeasure) = ∫ s in (0 : ℝ)..H, f s.toNNReal := by
  have he := measurableEmbedding_nnrealCoe
  have himg : ((↑) : ℝ≥0 → ℝ) '' Ioc 0 H = Ioc (0 : ℝ) H := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    · rintro ⟨hs, ht⟩
      exact ⟨⟨x, hs.le⟩, ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩, rfl⟩
  have hm : Measure.map NNReal.toReal (timeMeasure.restrict (Ioc 0 H)) =
      volume.restrict (Ioc (0 : ℝ) H) := by
    rw [timeMeasure, he.restrict_comap, he.map_comap,
      Measure.restrict_restrict he.measurableSet_range, himg]
    congr 1
    exact inter_eq_right.mpr fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  rw [intervalIntegral.integral_of_le H.coe_nonneg, ← hm,
    he.integral_map]
  simp only [Real.toNNReal_coe]

end
end MindFormal.A630NativeMargins
