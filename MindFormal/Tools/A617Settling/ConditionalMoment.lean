import MindFormal.Tools.A617Settling.ConditionalDamping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
set_option linter.style.header false

/-! The block endpoint is the conditioning time. No independence of the
entering coordinate and the block damping is required. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditional contraction can be multiplied by an unbounded, integrable,
past-measurable square. Integrability is proved by the unit damping bound. -/
theorem damped_square (past : MeasurableSpace Ω) (hpast : past ≤ mΩ)
    {Z A : Ω → ℝ} (hZ : Measurable[past] Z) (hZ2 : MemLp Z 2 μ)
    (hAm : @Measurable Ω ℝ mΩ inferInstance A)
    (hA : ∀ᵐ ω ∂μ, A ω ∈ Icc (0 : ℝ) 1)
    {γ : ℝ} (hc : μ[fun ω ↦ A ω ^ 2 | past] ≤ᵐ[μ] fun _ ↦ γ) :
    MemLp (fun ω ↦ A ω * Z ω) 2 μ ∧
      (∫ ω, (A ω * Z ω) ^ 2 ∂μ) ≤ γ * ∫ ω, Z ω ^ 2 ∂μ := by
  have hZa : @Measurable Ω ℝ mΩ inferInstance Z := hZ.mono hpast le_rfl
  have hAZm : @Measurable Ω ℝ mΩ inferInstance (fun ω ↦ A ω * Z ω) := hAm.mul hZa
  have hAZ2 : MemLp (fun ω ↦ A ω * Z ω) 2 μ := by
    apply hZ2.of_le_mul hAZm.aestronglyMeasurable (c := 1)
    filter_upwards [hA] with ω hω
    simp only [Real.norm_eq_abs, abs_mul, one_mul, abs_of_nonneg hω.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hω.2
  have hA2i : Integrable (fun ω ↦ A ω ^ 2) μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' (hAm.pow_const 2).aestronglyMeasurable
    filter_upwards [hA] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hω.1, hω.2, sq_nonneg (A ω - 1)]
  have hprod : Integrable (fun ω ↦ Z ω ^ 2 * A ω ^ 2) μ := by
    simpa only [mul_pow, mul_comm] using hAZ2.integrable_sq
  have hpull := condExp_mul_of_stronglyMeasurable_left
    ((hZ.pow_const 2).stronglyMeasurable) hprod hA2i
  have hpoint : μ[fun ω ↦ Z ω ^ 2 * A ω ^ 2 | past] ≤ᵐ[μ]
      fun ω ↦ γ * Z ω ^ 2 := by
    filter_upwards [hpull, hc] with ω he hω
    change μ[fun ω ↦ Z ω ^ 2 * A ω ^ 2 | past] ω =
      Z ω ^ 2 * μ[fun ω ↦ A ω ^ 2 | past] ω at he
    rw [he]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hω (sq_nonneg (Z ω))
  refine ⟨hAZ2, ?_⟩
  calc
    (∫ ω, (A ω * Z ω) ^ 2 ∂μ) =
        ∫ ω, Z ω ^ 2 * A ω ^ 2 ∂μ := by congr 1; funext ω; ring
    _ = ∫ ω, μ[fun ω ↦ Z ω ^ 2 * A ω ^ 2 | past] ω ∂μ :=
      (integral_condExp hpast).symm
    _ ≤ ∫ ω, γ * Z ω ^ 2 ∂μ :=
      integral_mono_ae integrable_condExp (hZ2.integrable_sq.const_mul γ) hpoint
    _ = γ * ∫ ω, Z ω ^ 2 ∂μ := integral_const_mul _ _

/-- A scalar recursion with strict contraction has a uniform bound. The
constant is available for every fixed finite preparation. -/
theorem uniform_recursion {z : ℕ → ℝ} {γ K : ℝ}
    (hγ : γ ∈ Ico (0 : ℝ) 1)
    (hstep : ∀ j, z (j + 1) ≤ γ * z j + K) (j : ℕ) :
    z j ≤ max (z 0) (K / (1 - γ)) := by
  have hd : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hfix : γ * (K / (1 - γ)) + K = K / (1 - γ) := by
    field_simp
    ring
  induction j with
  | zero => exact le_max_left _ _
  | succ j ih =>
    apply (hstep j).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left ih hγ.1) (le_refl K)).trans
    by_cases h : z 0 ≤ K / (1 - γ)
    · rw [max_eq_right h, hfix]
    · have hh : K / (1 - γ) ≤ z 0 := le_of_not_ge h
      rw [max_eq_left hh]
      have hK' : K ≤ (1 - γ) * z 0 := by simpa only [mul_comm] using (div_le_iff₀ hd).mp hh
      nlinarith only [hK']

end
end MindFormal.A617Settling
