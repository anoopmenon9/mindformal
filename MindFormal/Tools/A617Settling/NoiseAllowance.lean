import MindFormal.Tools.A617Settling.BlockMaximum
set_option linter.style.header false

/-! Four-unit noise allowances for bounded predictable rows of the
original Brownian source. No independence of the row is required. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

def originalBlockMaximum (a : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ (a + 4))) (ω : Ω) : ℝ :=
  noiseMaximum (fun t ω ↦ itoVecCont B (a + 4) f (a + t) ω -
    itoVecCont B (a + 4) f a ω) 4 ω

theorem original_four_unit_maximum (hB : BrownianFiltration μ ℱ B) (a : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ (a + 4))) {σ : ℝ}
    (hf : ∀ᵐ z ∂predMeasure ℱ μ (a + 4), ∑ j, (f j z) ^ 2 ≤ σ ^ 2) :
    MemLp (originalBlockMaximum (B := B) a f) 2 μ ∧
    lpNorm (originalBlockMaximum (B := B) a f) 2 μ ≤ 4 * |σ| ∧
    ∀ᵐ ω ∂μ, ∀ t ≤ (4 : ℝ≥0),
      |itoVecCont B (a + 4) f (a + t) ω - itoVecCont B (a + 4) f a ω| ≤
        originalBlockMaximum (B := B) a f ω := by
  have he := original_increment_energy hB (a + 4) a (a + 4)
    (le_add_of_nonneg_right (by norm_num)) le_rfl f hf
  have hm := martingale_block_maximum _ (itoVecCont_martingale hB (a + 4) f)
    (itoVecCont_spec hB (a + 4) f).1 a 4 he.1
  refine ⟨hm.1, ?_, hm.2.2⟩
  have hnorm := lpNorm_nonneg (f := originalBlockMaximum (B := B) a f) (p := 2) (μ := μ)
  have hsq := hm.2.1
  have he' : (∫ ω, (itoVecCont B (a + 4) f (a + 4) ω -
      itoVecCont B (a + 4) f a ω) ^ 2 ∂μ) ≤ 4 * σ ^ 2 := by
    simpa only [NNReal.coe_add, NNReal.coe_ofNat, add_sub_cancel_left] using he.2
  change lpNorm (originalBlockMaximum (B := B) a f) 2 μ ^ 2 ≤ _ at hsq
  nlinarith only [hsq, he', hnorm, abs_nonneg σ, sq_abs σ]

end
end MindFormal.A617Settling
