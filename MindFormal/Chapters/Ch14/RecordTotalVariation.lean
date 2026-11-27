import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Dirac.Basic

set_option linter.style.header false

/-! Probability total variation in its bounded-test convention (tests in
[0,1]). Indicator tests are included, so zero distance is equality of laws.
The kernel is fixed and supplied; no response kernel is constructed here. -/
namespace MindFormal.RecordTotalVariation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def tests (μ ν : Measure X) : Set ℝ :=
  {r | ∃ f : X → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
    r = |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|}

def tv (μ ν : Measure X) : ℝ := sSup (tests μ ν)

theorem zero_test (μ ν : Measure X) : 0 ∈ tests μ ν :=
  ⟨0, measurable_const, fun _ ↦ by simp, by simp⟩

theorem integrable_test (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (measurable : Measurable f) (bounded : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Integrable f μ := by
  apply Integrable.of_bound measurable.aestronglyMeasurable 1
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (bounded x).1]
    exact (bounded x).2

theorem integral_test (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (measurable : Measurable f) (bounded : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun x ↦ (bounded x).1), ?_⟩
  simpa using integral_mono (integrable_test μ measurable bounded) (integrable_const (1 : ℝ))
    (fun x ↦ (bounded x).2)

theorem bounded_tests (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (tests μ ν) := by
  refine ⟨1, ?_⟩
  rintro r ⟨f,hf,hb,rfl⟩
  have hμ := integral_test μ hf hb
  have hν := integral_test ν hf hb
  exact abs_le.mpr ⟨by linarith [hμ.1,hν.2], by linarith [hμ.2,hν.1]⟩

theorem nonneg (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ tv μ ν := le_csSup (bounded_tests μ ν) (zero_test μ ν)

theorem test_le (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ tv μ ν :=
  le_csSup (bounded_tests μ ν) ⟨f,hf,hb,rfl⟩

theorem le_of_tests (μ ν : Measure X) {d : ℝ}
    (bound : ∀ f : X → ℝ, Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ d) : tv μ ν ≤ d := by
  apply csSup_le ⟨0,zero_test μ ν⟩
  rintro _ ⟨f,hf,hb,rfl⟩
  exact bound f hf hb

theorem symm (μ ν : Measure X) : tv μ ν = tv ν μ := by
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨f,hf,hb,hr⟩
    exact ⟨f,hf,hb,hr.trans (abs_sub_comm _ _)⟩
  · rintro ⟨f,hf,hb,hr⟩
    exact ⟨f,hf,hb,hr.trans (abs_sub_comm _ _)⟩

theorem triangle (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : tv μ ρ ≤ tv μ ν + tv ν ρ := by
  apply le_of_tests
  intro f hf hb
  exact (abs_sub_le _ _ _).trans (add_le_add (test_le μ ν hf hb) (test_le ν ρ hf hb))

theorem eq_of_zero (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (zero : tv μ ν = 0) : μ = ν := by
  apply Measure.ext
  intro s hs
  have hb : ∀ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  have h := test_le μ ν (measurable_const.indicator hs) hb
  rw [zero, abs_nonpos_iff, sub_eq_zero] at h
  have he : μ.real s = ν.real s := by
    simpa only [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] using h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp he

theorem contraction (κ : Kernel X Y) [IsMarkovKernel κ]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tv μ ν := by
  apply le_of_tests
  intro f hf hb
  let g : X → ℝ := fun x ↦ ∫ y, f y ∂κ x
  have hg : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
  have hgb : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x ↦ integral_test (κ x) hf hb
  have integral_kernel (ρ : Measure X) [IsProbabilityMeasure ρ] :
      (∫ y, f y ∂(κ ∘ₘ ρ)) = ∫ x, g x ∂ρ := by
    have hi := integrable_test (κ ∘ₘ ρ) hf hb
    rw [Measure.comp_eq_comp_const_apply] at hi ⊢
    exact Kernel.integral_comp hi
  rw [integral_kernel μ, integral_kernel ν]
  exact test_le μ ν hg hgb

theorem equal_limits (κ : Kernel X Y) [IsMarkovKernel κ]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ι : Type*} (l : Filter ι) [NeBot l]
    (μn νn : ι → Measure X) [∀ n, IsProbabilityMeasure (μn n)]
    [∀ n, IsProbabilityMeasure (νn n)]
    (equal : ∀ n, κ ∘ₘ μn n = κ ∘ₘ νn n)
    (left_limit : Tendsto (fun n ↦ tv μ (μn n)) l (𝓝 0))
    (right_limit : Tendsto (fun n ↦ tv (νn n) ν) l (𝓝 0)) :
    κ ∘ₘ μ = κ ∘ₘ ν := by
  apply eq_of_zero
  apply le_antisymm _ (nonneg _ _)
  have hbound (n : ι) : tv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tv μ (μn n) + tv (νn n) ν := by
    have h := triangle (κ ∘ₘ μ) (κ ∘ₘ μn n) (κ ∘ₘ ν)
    rw [equal n] at h
    exact h.trans (add_le_add (by rw [← equal n]; exact contraction κ μ (μn n))
      (contraction κ (νn n) ν))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using left_limit.add right_limit) hbound

theorem separation (ρ₀ ρ₁ common : Measure Y) [IsProbabilityMeasure ρ₀]
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure common] {δ : ℝ}
    (separated : δ ≤ tv ρ₀ ρ₁) :
    δ / 2 ≤ tv ρ₀ common ∨ δ / 2 ≤ tv common ρ₁ := by
  have h := separated.trans (triangle ρ₀ common ρ₁)
  by_contra! hn
  linarith [hn.1,hn.2]

end
end MindFormal.RecordTotalVariation
