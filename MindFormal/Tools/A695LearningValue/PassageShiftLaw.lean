import MindFormal.Tools.A695LearningValue.PassageAtoms
import MindFormal.Tools.DeterministicBrownianShift.FiniteEnergyControl

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- Every measurable compact-path event has zero probability after a
finite-energy deterministic shift exactly when it did before that shift.
This follows from the installed original-source Cameron--Martin law and
its strictly positive density, without a law assumption on a desired event. -/
theorem corrected_paths_null_iff (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (S : Set (J → C(Icc (0 : ℝ≥0) H, ℝ))) (hS : MeasurableSet S) :
    μ (correctedPaths hB H f ⁻¹' S)=0 ↔ μ (sourcePaths hB H ⁻¹' S)=0 := by
  let := Fintype.ofFinite J
  have hf : HasLaw (linearIntegral hB H f) (gaussianReal 0 (energy H f)) μ := by
    simpa only [linearIntegral_eq] using integral_hasLaw hB H f
  have he := (corrected_paths_law hB H f).measure_mem_eq hS
  constructor
  · intro hz
    exact he.symm.trans ((tilt_equivalent hf).1 hz)
  · intro hz
    exact (tilt_equivalent hf).2 (he.trans hz)

end
end MindFormal.A695LearningValue
