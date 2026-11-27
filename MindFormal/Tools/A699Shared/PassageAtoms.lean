import MindFormal.Tools.A699Shared.MovingRace
import MindFormal.Tools.A699Shared.RaceInitial
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

/-- The constructed scalar CDF has exactly the entering-awareness atom;
its left value at zero is zero. These are identities, including zero
deadline and zero awareness, with no subthreshold hypothesis. -/
theorem movingPassageLaw_initial {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : ℝ≥0) (ν : ℝ≥0)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H)
    (start α : ℝ) (hs : 0 ≤ start)
    (w : Ω → C(HorizonTime (H : ℝ), ℝ)) (hw : Measurable w) :
    (movingPassageLaw μ H ν target ht start α w).real (Iic 0) =
      (if α ≤ start then 1 else 0) ∧
    (movingPassageLaw μ H ν target ht start α w) (Iio 0) = 0 := by
  constructor
  · change (μ.map _ (Iic 0)).toReal = _
    have hm : Measurable (fun ω ↦ movingFirstHit H.coe_nonneg ν target ht start α (w ω)) :=
      (movingFirstHit_measurable H.coe_nonneg ν target ht start α).comp hw
    rw [Measure.map_apply hm measurableSet_Iic]
    apply probability_of_ae_iff
    exact Eventually.of_forall fun ω ↦ by
      change movingFirstHit H.coe_nonneg ν target ht start α (w ω) ≤ 0 ↔ α ≤ start
      have hz : movingFirstHit H.coe_nonneg ν target ht start α (w ω) ≤ 0 ↔
          movingFirstHit H.coe_nonneg ν target ht start α (w ω) = 0 :=
        ⟨fun hh ↦ le_antisymm hh zero_le, fun hh ↦ hh.le⟩
      exact hz.trans (movingFirstHit_zero_iff H.coe_nonneg ν target ht hs α (w ω))
  · have he : Iio (0 : ℝ≥0∞) = ∅ := by
      ext t
      exact ⟨fun ht ↦ (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ t from zero_le)
        (show t < 0 from ht)).elim, False.elim⟩
    rw [he, measure_empty]

end
end MindFormal.A699Shared
