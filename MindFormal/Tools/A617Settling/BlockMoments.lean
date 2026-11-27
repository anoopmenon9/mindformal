import MindFormal.Tools.A617Settling.ConditionalMoment
import Mathlib.MeasureTheory.Function.L2Space
set_option linter.style.header false

/-! ST11 at the block endpoints. Damping is conditioned before the next
block is traversed; the block noise need not be independent of damping. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem lpNorm_two_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← toReal_eLpNorm, ← Lp.norm_toLp f hf,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem damped_lpNorm (past : MeasurableSpace Ω) (hpast : past ≤ mΩ)
    {Z A : Ω → ℝ} (hZ : Measurable[past] Z) (hZ2 : MemLp Z 2 μ)
    (hAm : @Measurable Ω ℝ mΩ inferInstance A)
    (hA : ∀ᵐ ω ∂μ, A ω ∈ Icc (0 : ℝ) 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hc : μ[fun ω ↦ A ω ^ 2 | past] ≤ᵐ[μ] fun _ ↦ γ) :
    MemLp (fun ω ↦ A ω * Z ω) 2 μ ∧
      lpNorm (fun ω ↦ A ω * Z ω) 2 μ ≤ Real.sqrt γ * lpNorm Z 2 μ := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨hm, hb⟩ := @damped_square Ω mΩ μ _ past hpast Z A hZ hZ2 hAm hA γ hc
  refine ⟨hm, ?_⟩
  rw [← lpNorm_two_sq hm, ← lpNorm_two_sq hZ2] at hb
  have hs := Real.sq_sqrt hγ
  have h0 := lpNorm_nonneg (f := fun ω ↦ A ω * Z ω) (p := 2) (μ := μ)
  have hz := lpNorm_nonneg (f := Z) (p := 2) (μ := μ)
  have hr := Real.sqrt_nonneg γ
  have hprod : 0 ≤ Real.sqrt γ * lpNorm Z 2 μ := mul_nonneg hr hz
  nlinarith only [hb, hs, h0, hprod]

def excess (b z : ℝ) : ℝ := max (|z| - b) 0

theorem excess_nonneg (b z : ℝ) : 0 ≤ excess b z := le_max_right _ _

/-- The bounded-drift part telescopes instead of being charged at every
block. The excess over b contracts with exactly the same damping factor. -/
theorem excess_step {a b z z' S : ℝ} (ha : 0 ≤ a) (hS : 0 ≤ S)
    (h : |z'| ≤ a * |z| + b * (1 - a) + S) :
    excess b z' ≤ a * excess b z + S := by
  apply max_le
  · have hm : |z| - b ≤ excess b z := le_max_left _ _
    have hh := mul_le_mul_of_nonneg_left hm ha
    nlinarith only [h, hh]
  · exact add_nonneg (mul_nonneg ha (excess_nonneg b z)) hS

/-- Minkowski on a single block, with the damping bound conditional on
the left endpoint and a fresh, potentially correlated block forcing S. -/
theorem lpNorm_step (past : MeasurableSpace Ω) (hpast : past ≤ mΩ)
    {Z Z' A S : Ω → ℝ} (hZ : Measurable[past] Z) (hZ2 : MemLp Z 2 μ)
    (hZ'm : @Measurable Ω ℝ mΩ inferInstance Z')
    (hAm : @Measurable Ω ℝ mΩ inferInstance A) (hS2 : MemLp S 2 μ)
    (hA : ∀ᵐ ω ∂μ, A ω ∈ Icc (0 : ℝ) 1) {γ K : ℝ} (hγ : 0 ≤ γ)
    (hc : μ[fun ω ↦ A ω ^ 2 | past] ≤ᵐ[μ] fun _ ↦ γ)
    (hb : ∀ᵐ ω ∂μ, |Z' ω| ≤ A ω * Z ω + S ω)
    (hK : lpNorm S 2 μ ≤ K) :
    MemLp Z' 2 μ ∧ lpNorm Z' 2 μ ≤ Real.sqrt γ * lpNorm Z 2 μ + K := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨hAZ2, hAZ⟩ :=
    @damped_lpNorm Ω mΩ μ _ past hpast Z A hZ hZ2 hAm hA γ hγ hc
  have hsum : MemLp (fun ω ↦ A ω * Z ω + S ω) 2 μ := hAZ2.add hS2
  have hm := hZ'm.aestronglyMeasurable (μ := μ)
  have hnorm : ∀ᵐ ω ∂μ, ‖Z' ω‖ ≤ A ω * Z ω + S ω := by
    simpa only [Real.norm_eq_abs] using hb
  refine ⟨hsum.mono' hm hnorm, ?_⟩
  have hmono : lpNorm Z' 2 μ ≤ lpNorm (fun ω ↦ A ω * Z ω + S ω) 2 μ :=
    ENNReal.toReal_mono hsum.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hnorm)
  exact hmono.trans ((lpNorm_add_le hAZ2 (by norm_num)).trans (add_le_add hAZ hK))

theorem geometric_recursion {z : ℕ → ℝ} {q K : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ j, z (j + 1) ≤ q * z j + K) (N : ℕ) :
    z N ≤ q ^ N * z 0 + K * ∑ j ∈ Finset.range N, q ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    apply (hstep N).trans
    have hh := mul_le_mul_of_nonneg_left ih hq
    rw [Finset.sum_range_succ, pow_succ]
    have hsum : q * (∑ j ∈ Finset.range N, q ^ j) + 1 =
        (∑ j ∈ Finset.range N, q ^ j) + q ^ N := by
      nlinarith only [geom_sum_mul q N]
    have he := congrArg (fun x : ℝ ↦ K * x) hsum
    nlinarith only [hh, he]

end
end MindFormal.A617Settling
