import MindFormal.Tools.PredictableVersion
set_option linter.style.header false

namespace MindFormal.GivenCompleteHistory
noncomputable section
open MeasureTheory Set
open MathFin.ItoIntegralL2 (timeMeasure measurableEmbedding_nnrealCoe)
open scoped NNReal

/-- Local integrability transfers without a global bound or moment. -/
theorem intervalIntegrable_of_time {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ≥0 → E} {T : ℝ≥0}
    (hg : IntegrableOn g (Ioc 0 T) timeMeasure) :
    IntervalIntegrable (fun t : ℝ ↦ g t.toNNReal) volume 0 T := by
  have he := measurableEmbedding_nnrealCoe
  have himg : ((↑) : ℝ≥0 → ℝ) '' Ioc 0 T = Ioc (0 : ℝ) T := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    · rintro ⟨hs, ht⟩
      exact ⟨⟨x, hs.le⟩, ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩, rfl⟩
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
  have hm : Measure.map NNReal.toReal (timeMeasure.restrict (Ioc 0 T)) =
      volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure, he.restrict_comap, he.map_comap,
      Measure.restrict_restrict he.measurableSet_range, himg]
    congr 1
    exact inter_eq_right.mpr fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  change Integrable _ (volume.restrict (Ioc (0 : ℝ) T))
  rw [← hm]
  apply he.integrable_map_iff.mpr
  simpa only [Function.comp_def, Real.toNNReal_coe, IntegrableOn] using hg

end
end MindFormal.GivenCompleteHistory
