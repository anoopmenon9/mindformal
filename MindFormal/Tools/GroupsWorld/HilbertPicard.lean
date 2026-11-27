import MindFormal.Tools.GroupsWorld.HilbertPaths
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The predictable L² Picard map for reflected Hilbert–Schmidt rows. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff
variable (c : HSLipschitzCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  (reflect : PathReflection I) {T : ℝ≥0} {x₀ : Ω → I → ℝ}

theorem memLp_solPath (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    MemLp (fun z : ℝ≥0 × Ω ↦ c.solPath hB reflect x₀ X z.1 z.2) 2
      (predMeasure ℱ μ T) := by
  have hsm := c.stronglyMeasurable_solPath hB reflect hnull hx₀ X
  have hg : Measurable[ℱ.predictable]
      fun z : ℝ≥0 × Ω ↦ ‖c.solPath hB reflect x₀ X z.1 z.2‖ₑ ^ 2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hsm.measurable.enorm.pow_const 2
  refine memLp_two_of_lintegral hsm.aestronglyMeasurable ?_
  rw [lintegral_predMeasure_cutSet, lintegral_cutSet' hg]
  have hbound : ∀ u, (∫⁻ ω, ‖c.solPath hB reflect x₀ X u ω‖ₑ ^ 2 ∂μ)
      ≤ (reflect.lip : ℝ≥0∞) ^ 2 * ∫⁻ ω,
        (⨆ r ≤ T, ‖c.freePath hB x₀ X r ω‖ₑ) ^ 2 ∂μ := by
    intro u
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [c.continuous_freePath hB x₀ X] with ω hω
    have h1 := enorm_reflectPath_le reflect T hω (min u T)
    rw [reflectPath_min] at h1
    calc
      ‖c.solPath hB reflect x₀ X u ω‖ₑ ^ 2
          ≤ (reflect.lip * ⨆ r ≤ min u T, ‖c.freePath hB x₀ X r ω‖ₑ) ^ 2 :=
        pow_le_pow_left₀ bot_le h1 2
      _ ≤ (reflect.lip * ⨆ r ≤ T, ‖c.freePath hB x₀ X r ω‖ₑ) ^ 2 :=
        pow_le_pow_left₀ bot_le (mul_le_mul_right (biSup_mono
          (f := fun r ↦ ‖c.freePath hB x₀ X r ω‖ₑ)
          fun r (hr : r ≤ min u T) ↦ hr.trans (min_le_right u T))
            (reflect.lip : ℝ≥0∞)) 2
      _ = _ := by ring
  calc
    (∫⁻ u in Set.Ioc 0 (min T T), ∫⁻ ω, ‖c.solPath hB reflect x₀ X u ω‖ₑ ^ 2
        ∂μ ∂timeMeasure)
        ≤ ∫⁻ _ in Set.Ioc 0 (min T T), (reflect.lip : ℝ≥0∞) ^ 2
          * ∫⁻ ω, (⨆ r ≤ T, ‖c.freePath hB x₀ X r ω‖ₑ) ^ 2 ∂μ ∂timeMeasure :=
      lintegral_mono hbound
    _ < ∞ := by
      rw [setLIntegral_const, timeMeasure_Ioc_zero]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top ENNReal.coe_lt_top)
        (c.lintegral_iSup_freePath_sq_lt_top hB hx₀ hx₀2 X T)) ENNReal.coe_lt_top

def picard (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) : Lp (I → ℝ) 2 (predMeasure ℱ μ T) :=
  (c.memLp_solPath hB reflect hnull hx₀ hx₀2 X).toLp _

theorem coeFn_picard (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ⇑(c.picard hB reflect hnull hx₀ hx₀2 X) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ c.solPath hB reflect x₀ X z.1 z.2 :=
  (c.memLp_solPath hB reflect hnull hx₀ hx₀2 X).coeFn_toLp

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
