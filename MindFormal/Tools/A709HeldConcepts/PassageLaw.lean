import MindFormal.Tools.A699Shared.PassageInverse
import MindFormal.Tools.A699Shared.ReferenceRace
import MindFormal.Tools.A699Shared.HeldRaceGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory
open A699Shared DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

theorem heldPassage_same_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {ℱ' : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω')}
    {B : Unit → ℝ≥0 → Ω → ℝ} {B' : Unit → ℝ≥0 → Ω' → ℝ}
    (hB : BrownianFiltration μ ℱ B) (hB' : BrownianFiltration μ' ℱ' B')
    (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (start α T : ℝ) :
    heldPassage hB ν G H start α T = heldPassage hB' ν G H start α T := by
  have he : μ.map (fun ω ↦ sourcePaths hB H ω ()) =
      μ'.map (fun ω ↦ sourcePaths hB' H ω ()) := by
    apply BrownianTube.map_horizonPath_eq (continuousSource_measurable hB ())
      (continuousSource_measurable hB' ()) (continuousSource_continuous hB ())
      (continuousSource_continuous hB' ())
    exact ((continuousSource_brownian hB ()).toIsPreBrownianReal.hasLaw_gaussianLimit
      (Measurable.of_eval (continuousSource_measurable hB ())).aemeasurable).map_eq.trans
      ((continuousSource_brownian hB' ()).toIsPreBrownianReal.hasLaw_gaussianLimit
        (Measurable.of_eval (continuousSource_measurable hB' ())).aemeasurable).map_eq.symm
  have hi : IdentDistrib (fun ω ↦ sourcePaths hB H ω ())
      (fun ω ↦ sourcePaths hB' H ω ()) μ μ' :=
    ⟨((measurable_pi_apply ()).comp (sourcePaths_measurable hB H)).aemeasurable,
      ((measurable_pi_apply ()).comp (sourcePaths_measurable hB' H)).aemeasurable, he⟩
  exact congrArg ENNReal.toReal ((hi.comp (heldClock_measurable ν G H start α T)).measure_mem_eq
    (measurableSet_Iic (a := (H : ℝ≥0∞))))

/-- The positive-branch full-pool price, with each view's own remaining
load. Clipping is retained outside these explicit positive hypotheses. -/
theorem positive_clip_cross_product {Jc Hc Jm Hm g : ℝ}
    (hc : 0 < Jc + Hc) (hm : 0 < Jm + Hm)
    (htc : 0 < max (Jc / (Jc + Hc) - g) 0)
    (htm : 0 < max (Jm / (Jm + Hm) - g) 0) :
    (max (Jm / (Jm + Hm) - g) 0 < max (Jc / (Jc + Hc) - g) 0 ↔
      Jm * Hc < Jc * Hm) := by
  have hpc : 0 < Jc / (Jc + Hc) - g := by
    simpa only [lt_max_iff, lt_self_iff_false, or_false] using htc
  have hpm : 0 < Jm / (Jm + Hm) - g := by
    simpa only [lt_max_iff, lt_self_iff_false, or_false] using htm
  rw [max_eq_left hpc.le, max_eq_left hpm.le, sub_lt_sub_iff_right,
    div_lt_div_iff₀ hm hc]
  constructor <;> intro h <;> nlinarith

end
end MindFormal.A709HeldConcepts
