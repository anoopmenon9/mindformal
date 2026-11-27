import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
set_option linter.style.header false

/-! The tight averaged-occupation branch of 19.13's existence criterion.
The kernel is arbitrary here; a native application must use the kernel
computed from the mind. No invariant measure is a supplied datum. -/
namespace MindFormal.FellerInvariant
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]

/-- The kernel's actual action on probability measures. -/
def step (μ : ProbabilityMeasure X) : ProbabilityMeasure X := ⟨κ ∘ₘ μ, inferInstance⟩

/-- Positive-length Cesàro mean of actual iterated laws, starting at μ. -/
def average (μ : ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨(n + 1 : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (n + 1),
    (((step κ)^[j] μ : ProbabilityMeasure X) : Measure X), by
    constructor
    simp [Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      ENNReal.inv_mul_cancel]⟩

variable [MetricSpace X] [BorelSpace X]

/-- The usual Feller condition on bounded continuous tests makes the
actual action on probability measures weakly continuous. Boundedness of
the transformed test follows from the Markov property. -/
theorem continuous_step
    (feller : ∀ f : X →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x)) :
    Continuous (step κ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let kf : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ ∫ y, f y ∂κ x) (feller f) ‖f‖ (fun x ↦ f.norm_integral_le_norm (κ x))
  have he (μ : ProbabilityMeasure X) :
      (∫ x, f x ∂(step κ μ : Measure X)) = ∫ x, kf x ∂(μ : Measure X) := by
    change (∫ x, f x ∂(κ ∘ₘ (μ : Measure X))) = _
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp (κ := Kernel.const Unit (μ : Measure X))
      (η := κ) (a := ()) (f.integrable _)
  simp_rw [he]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction kf

/-- Each test of the mean is the finite arithmetic mean of its iterated
expectations. Integrability follows from the bounded test and probability. -/
theorem integral_average (μ : ProbabilityMeasure X) (n : ℕ) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(average κ μ n : Measure X) =
      (∑ j ∈ Finset.range (n + 1), ∫ x, f x ∂((step κ)^[j] μ : Measure X)) /
        (n + 1 : ℝ) := by
  change ∫ x, f x ∂((n + 1 : ℝ≥0∞)⁻¹ •
    ∑ j ∈ Finset.range (n + 1), ((step κ)^[j] μ : Measure X)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun j _ ↦ f.integrable _)]
  simp [ENNReal.toReal_inv, ENNReal.toReal_add, smul_eq_mul, div_eq_mul_inv, mul_comm]

omit [IsMarkovKernel κ] [MetricSpace X] [BorelSpace X] in
/-- Kernel composition distributes over a finite entering measure sum. -/
theorem comp_sum (s : Finset ℕ) (μ : ℕ → Measure X) :
    κ ∘ₘ (∑ j ∈ s, μ j) = ∑ j ∈ s, κ ∘ₘ μ j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The average's one-step defect telescopes to the two endpoints. -/
theorem average_defect (μ : ProbabilityMeasure X) (n : ℕ) (f : X →ᵇ ℝ) :
    (∫ x, f x ∂(step κ (average κ μ n) : Measure X)) -
      (∫ x, f x ∂(average κ μ n : Measure X)) =
      ((∫ x, f x ∂((step κ)^[n + 1] μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)) /
        (n + 1 : ℝ) := by
  have hstep : (step κ (average κ μ n) : Measure X) =
      (n + 1 : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (n + 1),
        ((step κ)^[j + 1] μ : Measure X) := by
    change κ ∘ₘ ((n + 1 : ℝ≥0∞)⁻¹ •
      ∑ j ∈ Finset.range (n + 1), ((step κ)^[j] μ : Measure X)) = _
    rw [Measure.comp_smul, comp_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Function.iterate_succ_apply']
    rfl
  rw [hstep, integral_smul_measure,
    integral_finsetSum_measure (fun j _ ↦ f.integrable _), integral_average]
  have htoreal : (n + 1 : ℝ≥0∞).toReal = (n + 1 : ℝ) := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  rw [ENNReal.toReal_inv, htoreal, smul_eq_mul]
  rw [mul_comm, ← div_eq_mul_inv, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun j ↦ ∫ x, f x ∂((step κ)^[j] μ : Measure X))]
  rfl

/-- The finite defect is bounded uniformly by twice the test norm divided
by the number of encounters. This uses no recurrence or invariant premise. -/
theorem average_defect_bound (μ : ProbabilityMeasure X) (n : ℕ) (f : X →ᵇ ℝ) :
    |(∫ x, f x ∂(step κ (average κ μ n) : Measure X)) -
      (∫ x, f x ∂(average κ μ n : Measure X))| ≤ 2 * ‖f‖ / (n + 1 : ℝ) := by
  rw [average_defect, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ |∫ x, f x ∂((step κ)^[n + 1] μ : Measure X)| +
        |∫ x, f x ∂(μ : Measure X)| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_integral_le_norm _) (f.norm_integral_le_norm _)
    _ = _ := by ring

/-- Every bounded continuous test of the Cesàro defect tends to zero. -/
theorem average_defect_tendsto (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    Tendsto (fun n ↦ (∫ x, f x ∂(step κ (average κ μ n) : Measure X)) -
      (∫ x, f x ∂(average κ μ n : Measure X))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact squeeze_zero_norm (fun n ↦ average_defect_bound κ μ n f)
    (tendsto_const_nhds.div_atTop hn)

/-- OM1's weak existence certificate. Feller means continuity of the
kernel's action on the weak topology of probability measures. Tightness
concerns the computed Cesàro laws. Prokhorov, telescoping and continuity
construct an invariant probability; uniqueness and mixing are not inferred. -/
theorem exists_invariant [SeparableSpace X] (μ : ProbabilityMeasure X)
    (feller : Continuous (step κ))
    (tight : IsTightMeasureSet
      {ν : Measure X | ∃ n, ν = (average κ μ n : Measure X)}) :
    ∃ π : ProbabilityMeasure X, κ ∘ₘ (π : Measure X) = π := by
  have hc : IsCompact (closure (range (average κ μ))) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert tight using 1
    ext ν
    simp only [mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨p, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨average κ μ n, ⟨n, rfl⟩, rfl⟩
  obtain ⟨π, _, φ, hφ, hlim⟩ := hc.isSeqCompact
    (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨π, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h0 := (average_defect_tendsto κ μ f).comp hφ.tendsto_atTop
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (feller.continuousAt.tendsto.comp hlim) f).sub
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f)
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h0)

end
end MindFormal.FellerInvariant
