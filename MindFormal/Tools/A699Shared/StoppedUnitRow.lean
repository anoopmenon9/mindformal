import MindFormal.Tools.A699Shared.ConstantRows
import MindFormal.Tools.GroupsWorld.EnergyRestriction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- The original unit Brownian row stopped at a finite stopping time.
Neither its stochastic integral nor its quadratic energy is an input. -/
def stoppedUnitRow (H : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : OriginalRow ℱ μ H Unit :=
  restrictRow H (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ)
    (constantOriginalRow H (fun _ ↦ 1))

theorem stoppedUnitRow_coeff (H : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ z ∂predMeasure ℱ μ H,
      stoppedUnitRow (μ := μ) H hτ () z = if z.1 ≤ τ z.2 then 1 else 0 := by
  filter_upwards [coeFn_indicatorCLM _ (measurableSet_stopSet hτ)
    (constRow (ℱ := ℱ) (μ := μ) H 1), coeFn_constRow (ℱ := ℱ) (μ := μ) H 1]
    with z hi hc
  change stoppedUnitRow H hτ () z = _
  change stoppedUnitRow H hτ () z = _ at hi
  rw [hi]
  by_cases hs : z.1 ≤ τ z.2
  · rw [indicator_of_mem (show z ∈ stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)) from
      WithTop.coe_le_coe.2 hs), hc, ite_eq_left hs]
  · rw [indicator_of_notMem (show z ∉ stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)) from
      fun hh ↦ hs (WithTop.coe_le_coe.1 hh)), ite_eq_right hs]

theorem stoppedUnitRow_energy (H : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ z ∂predMeasure ℱ μ H,
      rowEnergyDensity (stoppedUnitRow (μ := μ) H hτ) z = if z.1 ≤ τ z.2 then 1 else 0 := by
  filter_upwards [stoppedUnitRow_coeff (μ := μ) H hτ] with z hz
  rw [rowEnergyDensity_eq, tsum_fintype, Fintype.sum_unique, hz]
  split_ifs <;> norm_num

theorem stoppedUnitRow_energy_sections (H : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity (stoppedUnitRow (μ := μ) H hτ) (s, ω) =
        if (s : WithTop ℝ≥0) ≤ (τ ω : WithTop ℝ≥0) then 1 else 0 := by
  have hm : Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ if z.1 ≤ τ z.2 then (1 : ℝ) else 0) := by
    have he : (fun z : ℝ≥0 × Ω ↦ if z.1 ≤ τ z.2 then (1 : ℝ) else 0) =
        (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      simp only [Set.indicator_apply, stopSet, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    rw [he]
    exact measurable_const.indicator (measurableSet_stopSet hτ)
  simpa only [WithTop.coe_le_coe] using ae_ae_of_ae_predMeasure
    (measurableSet_eq_fun (rowEnergyDensity_measurable (stoppedUnitRow H hτ)) hm)
    (stoppedUnitRow_energy (μ := μ) H hτ)

theorem stoppedUnitRow_integral
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (hτH : ∀ ω, τ ω ≤ H) :
    ∀ᵐ ω ∂μ, ∀ s, rowCont hB H (stoppedUnitRow H hτ) s ω =
      B () (min s (τ ω)) ω - B () 0 ω := by
  have h := stopped_constant_row hB H (fun _ : Unit ↦ 1) (stoppedUnitRow H hτ) hτ
    (fun j ↦ by cases j; exact stoppedUnitRow_coeff H hτ)
  filter_upwards [h] with ω hω s
  simpa only [Fintype.sum_unique, one_mul,
    min_eq_left ((min_le_right s (τ ω)).trans (hτH ω))] using hω s

end
end MindFormal.A699Shared
