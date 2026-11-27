import MindFormal.Tools.A695LogicPaper.ClockMeasure

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PhysicalClock
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration
open MathFin.ItoIntegralCLM (timeMeasure_T)

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predictable square integrability survives a physical clock in any
finite-dimensional state space. This concerns the actual coefficients. -/
theorem memLp_clock (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [SFinite μ]
    (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) {f : ℝ≥0 × Ω → E}
    (hf : MemLp f 2 (predMeasure ℱ μ (γ * T))) :
    MemLp (fun z ↦ (γ:ℝ) • f (calendar γ z)) 2
      (predMeasure (filtration ℱ γ) μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : MemLp f 2
      (@Measure.map _ _ (filtration ℱ γ).predictable ℱ.predictable
        (calendar γ) (predMeasure (filtration ℱ γ) μ T)) := by
    rw [predictable_map ℱ μ γ hγ T]
    exact hf.smul_measure (by simp [hγ.ne'])
  exact (hm.comp_of_map (calendar_predictable ℱ γ hγ).aemeasurable).const_smul (γ:ℝ)

/-- The ordinary drift integral has the compensating physical-time
factor on every finite interval, on the same sample path. -/
theorem integral_clock [CompleteSpace E] (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0)
    {f : ℝ≥0 → E} (hf : StronglyMeasurable f) :
    ∫ t, (γ:ℝ) • f (γ*t) ∂timeMeasure_T T=∫ t, f t ∂timeMeasure_T (γ*T) := by
  have hi := integral_map_of_stronglyMeasurable
    (μ := timeMeasure_T T) (show Measurable (fun t : ℝ≥0 ↦ γ*t) by fun_prop) hf
  rw [time_map γ hγ T,integral_smul_measure] at hi
  rw [integral_smul,← hi]
  simp only [ENNReal.toReal_inv,ENNReal.coe_toReal,smul_smul]
  rw [mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hγ.ne'),one_smul]

end
end MindFormal.A695LogicPaper.PhysicalClock
