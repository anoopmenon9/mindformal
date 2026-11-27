import MindFormal.Tools.A617Settling.CorrectedMGF
import MindFormal.Tools.A617Settling.BlockMoments
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld A617Settling
open scoped NNReal ENNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- An explicit second-moment price for the original bounded adapted
Girsanov density. Only the actual predictable energy bound is used; no
deterministic or independent integrand assumption occurs. -/
theorem likelihood_second_moment (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {K C : ℝ} (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (hC : ∀ᵐ ω ∂μ, rowEnergyPath (finiteRow T f) T ω ≤ C) :
    MemLp (boundedLikelihood hB T f) 2 μ ∧
    (∫ ω, boundedLikelihood hB T f ω ^ 2 ∂μ) ≤ Real.exp C := by
  have h2 j : ∀ᵐ p ∂predMeasure ℱ μ T, |((2 : ℝ) • f j) p| ≤ 2 * K := by
    filter_upwards [hf j, Lp.coeFn_smul (2 : ℝ) (f j)] with p hp he
    rw [he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  have hn := boundedLikelihood_normalized hB T (fun j ↦ (2 : ℝ) • f j)
    (2 * K) (mul_nonneg (by norm_num) hK) h2
  have hb : ∀ᵐ ω ∂μ, boundedLikelihood hB T f ω ^ 2 ≤
      Real.exp C * boundedLikelihood hB T (fun j ↦ (2 : ℝ) • f j) ω := by
    filter_upwards [hC, finiteEnergy_smul T (2 : ℝ) f,
      Lp.coeFn_smul (2 : ℝ) (itoVec hB T f)] with ω hc hq hi
    simp only [boundedLikelihood, itoVec_smul, hi, Pi.smul_apply, smul_eq_mul, hq]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  have hm := (boundedLikelihood_measurable hB T f).pow_const 2
  have hi : Integrable (fun ω ↦ boundedLikelihood hB T f ω ^ 2) μ :=
    (hn.1.const_mul (Real.exp C)).mono' hm.aestronglyMeasurable
      (hb.mono fun ω h ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg
          (sq_nonneg (boundedLikelihood hB T f ω))] using h)
  refine ⟨(memLp_two_iff_integrable_sq
    (boundedLikelihood_measurable hB T f).aestronglyMeasurable).mpr hi, ?_⟩
  exact (integral_mono_ae hi (hn.1.const_mul (Real.exp C)) hb).trans_eq (by
    rw [integral_const_mul, hn.2, mul_one])

/-- L1 distance from one is bounded by the square root of the density's
second centered moment. This estimate controls every measurable event. -/
theorem probability_l1_le_sqrt {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    (∫ ω, |Z ω| ∂μ) ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂μ) := by
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (f := Z) (g := fun _ ↦ (1 : ℝ)) (by simpa using hZ) (by simpa using memLp_const 1)
  simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two, sq_abs, one_pow,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul, Real.one_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_one] using hh

theorem likelihood_l1_price (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {K C : ℝ} (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (hC : ∀ᵐ ω ∂μ, rowEnergyPath (finiteRow T f) T ω ≤ C) :
    (∫ ω, |boundedLikelihood hB T f ω - 1| ∂μ) ≤ Real.sqrt (Real.exp C - 1) := by
  obtain ⟨h2, hb⟩ := likelihood_second_moment hB T f hK hf hC
  have hn := boundedLikelihood_normalized hB T f K hK hf
  have he : (∫ ω, (boundedLikelihood hB T f ω - 1) ^ 2 ∂μ) =
      (∫ ω, boundedLikelihood hB T f ω ^ 2 ∂μ) - 1 := by
    simp_rw [sub_sq, mul_one, one_pow]
    rw [integral_add (show Integrable (fun ω ↦
        boundedLikelihood hB T f ω ^ 2 - 2 * boundedLikelihood hB T f ω) μ from
      h2.integrable_sq.sub (hn.1.const_mul 2)) (integrable_const 1),
      integral_sub h2.integrable_sq (hn.1.const_mul 2)]
    simp only [mul_one, integral_const_mul, hn.2, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, smul_eq_mul]
    ring
  have hl := probability_l1_le_sqrt (h2.sub (memLp_const 1))
  simp only [Pi.sub_apply] at hl
  exact hl.trans (Real.sqrt_le_sqrt (by rw [he]; linarith))

end
end MindFormal.A699Shared
