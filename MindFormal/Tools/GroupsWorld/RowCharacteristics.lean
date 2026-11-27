import MindFormal.Tools.GroupsWorld.EnergyRestriction
set_option linter.style.header false

/-! A scalar square root of the integrated row energy, used only to match
the bracket-density notation of the generic partition lemmas. It does not
introduce a new Brownian driver. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}

def rowVarianceAmplitude {T : ℝ≥0} (f : OriginalRow ℱ μ T J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt ((Ioc (0 : ℝ≥0) T).indicator (fun s ↦ rowEnergyDensity f (s, ω)) t)

omit [Countable J] in
theorem rowVarianceAmplitude_sq {T : ℝ≥0} (f : OriginalRow ℱ μ T J) (t : ℝ≥0) (ω : Ω) :
    rowVarianceAmplitude f t ω ^ 2 =
      (Ioc (0 : ℝ≥0) T).indicator (fun s ↦ rowEnergyDensity f (s, ω)) t :=
  Real.sq_sqrt ((indicator_nonneg fun s _ ↦ rowEnergyDensity_nonneg f (s, ω)) t)

omit [Countable J] in
theorem integral_rowVarianceAmplitude_sq {T : ℝ≥0} (f : OriginalRow ℱ μ T J)
    (a : ℝ≥0) (ω : Ω) :
    (∫ s in Ioc 0 a, rowVarianceAmplitude f s ω ^ 2 ∂timeMeasure) = rowEnergyPath f a ω := by
  simp_rw [rowVarianceAmplitude_sq]
  rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self]
  rfl

theorem rowVarianceAmplitude_sq_integrable [SFinite μ] {T : ℝ≥0}
    (f : OriginalRow ℱ μ T J) (a : ℝ≥0) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ rowVarianceAmplitude f s ω ^ 2) (Ioc 0 a) timeMeasure := by
  have hi := integrable_of_integrable_trim ℱ.predictable_le_prod (rowEnergyDensity_integrable f)
  filter_upwards [hi.prod_left_ae] with ω hω
  change IntegrableOn (fun s ↦ rowEnergyDensity f (s, ω)) (Ioc 0 T) timeMeasure at hω
  simp_rw [rowVarianceAmplitude_sq]
  exact hω.integrable_indicator measurableSet_Ioc |>.integrableOn

end
end MindFormal.GroupsWorld
