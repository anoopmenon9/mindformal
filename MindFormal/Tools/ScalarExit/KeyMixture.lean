import MindFormal.Tools.ScalarExit.Scale
import Mathlib.MeasureTheory.Measure.Real
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory

/-- Selecting a constant external key with the stated frequency changes
only the question instrument. This is a mixture of the same original law. -/
theorem key_mixture_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : Set Ω)
    (hA : MeasurableSet A) (hB : MeasurableSet B) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    let ν := ENNReal.ofReal w • Measure.map (fun ω : Ω ↦ (true,ω)) μ+
      ENNReal.ofReal (1-w) • Measure.map (fun ω : Ω ↦ (false,ω)) μ
    IsProbabilityMeasure ν ∧
      ν.real (({true} ×ˢ A) ∪ ({false} ×ˢ B))=w*μ.real A+(1-w)*μ.real B := by
  let ν := ENNReal.ofReal w • Measure.map (fun ω : Ω ↦ (true,ω)) μ+
      ENNReal.ofReal (1-w) • Measure.map (fun ω : Ω ↦ (false,ω)) μ
  have hmT : Measurable (fun ω : Ω ↦ (true,ω)) := measurable_const.prodMk measurable_id
  have hmF : Measurable (fun ω : Ω ↦ (false,ω)) := measurable_const.prodMk measurable_id
  have hm : MeasurableSet (({true} ×ˢ A) ∪ ({false} ×ˢ B)) :=
    ((measurableSet_singleton true).prod hA).union ((measurableSet_singleton false).prod hB)
  let := Measure.isFiniteMeasure_map μ (fun ω : Ω ↦ (true,ω))
  let := Measure.isFiniteMeasure_map μ (fun ω : Ω ↦ (false,ω))
  have hw' : 0 ≤ 1-w := sub_nonneg.mpr hw.2
  constructor
  · constructor
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      Measure.map_apply hmT MeasurableSet.univ,Measure.map_apply hmF MeasurableSet.univ,
      preimage_univ,measure_univ,mul_one]
    rw [← ENNReal.ofReal_add hw.1 hw',show w+(1-w)=1 by ring,ENNReal.ofReal_one]
  · rw [measureReal_add_apply (by
      simp only [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (by
      simp only [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal hw.1,ENNReal.toReal_ofReal hw',
      map_measureReal_apply hmT hm,map_measureReal_apply hmF hm]
    simp

end
end MindFormal.ScalarExit
