import MindFormal.Tools.A617Settling.BlockMoments
set_option linter.style.header false

/-! L2 forcing allowance on a four-unit block. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem forcing_allowance (K : Ω → ℝ) (hK : MemLp K 2 μ) {b ε : ℝ}
    (hb : 0 ≤ b) (hbound : lpNorm K 2 μ ≤ 4 * ε) :
    MemLp (fun ω ↦ 4 * b + 2 * K ω) 2 μ ∧
    lpNorm (fun ω ↦ 4 * b + 2 * K ω) 2 μ ≤ 4 * b + 8 * ε := by
  have hc : MemLp (fun _ : Ω ↦ 4 * b) 2 μ := memLp_const _
  have hs : MemLp (fun ω ↦ 2 * K ω) 2 μ := hK.const_mul 2
  refine ⟨hc.add hs, ?_⟩
  have hn := lpNorm_add_le hc (g := fun ω ↦ 2 * K ω) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hcn : lpNorm (fun _ : Ω ↦ 4 * b) 2 μ = 4 * b := by
    simp [Real.norm_eq_abs, abs_of_nonneg hb]
  have hsn : lpNorm (fun ω ↦ 2 * K ω) 2 μ = 2 * lpNorm K 2 μ := by
    simpa [Pi.smul_def, smul_eq_mul] using
      lpNorm_const_smul (2 : ℝ) K μ (p := 2)
  rw [hcn, hsn] at hn
  change lpNorm (fun ω ↦ 4 * b + 2 * K ω) 2 μ ≤ 4 * b + 2 * lpNorm K 2 μ at hn
  nlinarith only [hn, hbound]

end
end MindFormal.A617Settling
