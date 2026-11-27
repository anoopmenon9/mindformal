import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Product integration of a measurable family of centered Gaussian
fibres. The fibre-law identification is an explicit premise of this pure
tool and must be derived before use on a native process. -/
theorem gaussian_mixture_moments (F : X → Ω → ℝ) (Q : X → ℝ≥0)
    (hF : Measurable (Function.uncurry F)) (hQ : Measurable Q)
    (hlaw : ∀ x, HasLaw (F x) (gaussianReal 0 (Q x)) μ)
    (M : ℝ) (hb : ∀ x, (Q x : ℝ) ≤ M) :
    MemLp (Function.uncurry F) 2 (ν.prod μ) ∧
      (∫ z, F z.1 z.2 ∂ν.prod μ) = 0 ∧
      Var[Function.uncurry F; ν.prod μ] = ∫ x, (Q x : ℝ) ∂ν := by
  have hm x : (∫ ω, F x ω ∂μ) = 0 := by simpa using (hlaw x).integral_eq
  have h2 x : Integrable (fun ω ↦ (F x ω)^2) μ :=
    (hlaw x).hasGaussianLaw.memLp_two.integrable_sq
  have hs x : (∫ ω, (F x ω)^2 ∂μ) = (Q x : ℝ) := by
    have h := (hlaw x).variance_eq
    rw [variance_eq_integral (hlaw x).aemeasurable, hm] at h
    simpa only [sub_zero, variance_id_gaussianReal] using h
  have hqi : Integrable (fun x ↦ (Q x : ℝ)) ν := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (measurable_subtype_coe.comp hQ).aestronglyMeasurable M
    exact .of_forall fun x ↦ by
      change ‖(Q x : ℝ)‖ ≤ M
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Q x).coe_nonneg] using hb x
  have hsq : Integrable (fun z : X × Ω ↦ (F z.1 z.2)^2) (ν.prod μ) := by
    apply (integrable_prod_iff (hF.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨.of_forall h2, ?_⟩
    convert hqi using 1
    funext x
    change (∫ y, |(F x y)^2| ∂μ) = (Q x : ℝ)
    simpa only [abs_sq] using hs x
  have hlp : MemLp (Function.uncurry F) 2 (ν.prod μ) :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hsq
  have hmean : (∫ z, F z.1 z.2 ∂ν.prod μ) = 0 := by
    change (∫ z, Function.uncurry F z ∂ν.prod μ) = 0
    rw [integral_prod _ (hlp.integrable (by norm_num))]
    simp only [Function.uncurry_def, hm, integral_zero]
  refine ⟨hlp, hmean, ?_⟩
  rw [variance_eq_integral hF.aemeasurable]
  change (∫ z, (F z.1 z.2 - ∫ x, F x.1 x.2 ∂ν.prod μ)^2 ∂ν.prod μ) = _
  rw [hmean]
  simp only [sub_zero]
  rw [integral_prod _ hsq]
  simp only [hs]

/-- A positive-variance Gaussian mixture puts positive mass in every
nonempty scalar interval, even when its mixing law is singular. -/
theorem gaussian_mixture_interval (F : X → Ω → ℝ) (Q : X → ℝ≥0)
    (hF : Measurable (Function.uncurry F))
    (hlaw : ∀ x, HasLaw (F x) (gaussianReal 0 (Q x)) μ)
    (hQ : ∀ x, Q x ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < (ν.prod μ) {z | F z.1 z.2 ∈ Ioo a b} := by
  let A : Set (X × Ω) := (Function.uncurry F) ⁻¹' Ioo a b
  have hA : MeasurableSet A := hF measurableSet_Ioo
  have hp x : μ {ω | F x ω ∈ Ioo a b} ≠ 0 := by
    intro hz
    have hg : gaussianReal 0 (Q x) (Ioo a b) = 0 := by
      rw [← (hlaw x).map_eq, Measure.map_apply_of_aemeasurable
        (hlaw x).aemeasurable measurableSet_Ioo]
      exact hz
    have hv := gaussianReal_absolutelyContinuous' 0 (hQ x) hg
    exact (isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr hab)) hv
  apply pos_iff_ne_zero.mpr
  intro hz
  change (ν.prod μ) A = 0 at hz
  rw [Measure.prod_apply hA] at hz
  have he := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA)).mp hz
  obtain ⟨x, hx⟩ := he.exists
  exact hp x hx

end
end MindFormal.CompanionExchange
