import MindFormal.Tools.CompanionObservation.Testing
import MindFormal.Tools.KernelPoisson

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory ProbabilityTheory
open CompanionObservation
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A measurable read whose range has width q tests two probabilities
with advantage at most q times their bounded-test total variation. -/
theorem oscillation_bound (μ ζ : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ζ] (f : X → ℝ) (hf : Measurable f)
    (a q : ℝ) (hq : 0 ≤ q) (range : ∀ x, f x ∈ Icc a (a + q)) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ζ| ≤ q * recordTV μ ζ := by
  have hi (η : Measure X) [IsProbabilityMeasure η] : Integrable f η := by
    apply Integrable.of_bound hf.aestronglyMeasurable (|a| + q)
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(range x).1, neg_abs_le a],
        by linarith [(range x).2, le_abs_self a]⟩
  by_cases hz : q = 0
  · have he : f = fun _ ↦ a := funext fun x ↦ by
      have h := range x
      rw [hz, add_zero] at h
      exact le_antisymm h.2 h.1
    simp [he, hz]
  · have hp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    let g : X → ℝ := fun x ↦ (f x - a) / q
    have hg : Measurable g := (hf.sub_const a).div_const q
    have hb : ∀ x, g x ∈ Icc (0 : ℝ) 1 := by
      intro x
      exact ⟨div_nonneg (sub_nonneg.mpr (range x).1) hq,
        (div_le_one hp).mpr (by linarith [(range x).2])⟩
    have he (η : Measure X) [IsProbabilityMeasure η] :
        (∫ x, g x ∂η) = ((∫ x, f x ∂η) - a) / q := by
      dsimp [g]
      rw [integral_div, integral_sub (hi η) (integrable_const a)]
      simp
    have hc : (∫ x, f x ∂μ) - ∫ x, f x ∂ζ =
        q * ((∫ x, g x ∂μ) - ∫ x, g x ∂ζ) := by
      rw [he μ, he ζ]
      field_simp
      ring
    rw [hc, abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (tv_test_bound μ ζ hg hb) hq

/-- The genuine Doeblin contraction, with INITIAL total variation on the
right, for the actual homogeneous complete-state kernel. Includes ε=1. -/
theorem minorized_contraction (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞) (hε : ε ≤ 1)
    (minor : ∀ x, ε • ν ≤ κ x)
    (μ ζ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ζ] :
    recordTV (κ ∘ₘ μ) (κ ∘ₘ ζ) ≤ (1 - ε).toReal * recordTV μ ζ := by
  apply csSup_le (show (tvTests (κ ∘ₘ μ) (κ ∘ₘ ζ)).Nonempty from
    ⟨0, 0, measurable_const, fun _ ↦ by simp, by simp⟩)
  rintro _ ⟨f, hf, hb, rfl⟩
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2
  rw [KernelPoisson.integral_comp κ μ hf hnorm, KernelPoisson.integral_comp κ ζ hf hnorm]
  let r := MinorizedInvariant.residual κ ν ε hε minor
  let a := ε.toReal * ∫ x, f x ∂ν
  have hfin : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  apply oscillation_bound μ ζ _ hf.stronglyMeasurable.integral_kernel.measurable
    a (1 - ε).toReal ENNReal.toReal_nonneg
  intro x
  have hs : κ x = r x + ε • ν := by
    exact (congrArg (fun η : Kernel X X ↦ η x)
      (MinorizedInvariant.residual_add κ ν ε hε minor)).symm
  have hi : Integrable f (r x) := MinorizedInvariant.bounded_integrable _ hf hnorm
  have hirange : (∫ y, f y ∂r x) ∈ Icc (0 : ℝ) (1 - ε).toReal := by
    refine ⟨integral_nonneg (fun y ↦ (hb y).1), ?_⟩
    have ht := integral_mono hi (integrable_const (1 : ℝ)) (fun y ↦ (hb y).2)
    simpa [measureReal_def, r, MinorizedInvariant.residual_mass] using ht
  rw [hs, integral_add_measure hi ((test_integrable ν hf hb).smul_measure hfin),
    integral_smul_measure]
  simp only [smul_eq_mul]
  exact ⟨by dsimp only [a]; linarith [hirange.1],
    by dsimp only [a]; linarith [hirange.2]⟩

end
end MindFormal.CompanionSocial
