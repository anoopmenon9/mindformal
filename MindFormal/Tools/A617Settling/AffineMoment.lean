import MindFormal.Tools.A617Settling.BlockMoments
set_option linter.style.header false

/-! Ordinary L2 iteration for reflected activity and trace estimates. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem affine_lpNorm_step {Z S F : Ω → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hZ : MemLp Z 2 μ) (hS : MemLp S 2 μ) (hF : Measurable F)
    (hb : ∀ᵐ ω ∂μ, |F ω| ≤ q * Z ω + S ω) :
    MemLp F 2 μ ∧ lpNorm F 2 μ ≤ q * lpNorm Z 2 μ + lpNorm S 2 μ := by
  have hqZ : MemLp (fun ω ↦ q * Z ω) 2 μ := hZ.const_mul q
  have hsum : MemLp (fun ω ↦ q * Z ω + S ω) 2 μ := hqZ.add hS
  have hnorm : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ q * Z ω + S ω := by
    simpa only [Real.norm_eq_abs] using hb
  refine ⟨hsum.mono' hF.aestronglyMeasurable hnorm, ?_⟩
  have hmono : lpNorm F 2 μ ≤ lpNorm (fun ω ↦ q * Z ω + S ω) 2 μ :=
    ENNReal.toReal_mono hsum.eLpNorm_ne_top
      (eLpNorm_mono_ae_real hF.aestronglyMeasurable hnorm)
  have hscale : lpNorm (fun ω ↦ q * Z ω) 2 μ = q * lpNorm Z 2 μ := by
    simpa [Pi.smul_def, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hq] using
      lpNorm_const_smul q Z μ (p := 2)
  have hsum_bound := lpNorm_add_le hqZ (g := S) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change lpNorm (fun ω ↦ q * Z ω + S ω) 2 μ ≤ _ at hsum_bound
  rw [hscale] at hsum_bound
  exact hmono.trans hsum_bound

theorem affine_uniform_blocks (Z S : ℕ → Ω → ℝ) {q K : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) (hZ : ∀ n, Measurable (Z n)) (hZ0 : MemLp (Z 0) 2 μ)
    (hS : ∀ n, MemLp (S n) 2 μ) (hK : ∀ n, lpNorm (S n) 2 μ ≤ K)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |Z (n + 1) ω| ≤ q * Z n ω + S n ω) :
    ∀ n, MemLp (Z n) 2 μ ∧ lpNorm (Z n) 2 μ ≤
      max (lpNorm (Z 0) 2 μ) (K / (1 - q)) := by
  have h2 : ∀ n, MemLp (Z n) 2 μ := by
    intro n
    induction n with
    | zero => exact hZ0
    | succ n ih => exact (affine_lpNorm_step hq.1 ih (hS n) (hZ _) (hb n)).1
  have hstep n : lpNorm (Z (n + 1)) 2 μ ≤ q * lpNorm (Z n) 2 μ + K :=
    (affine_lpNorm_step hq.1 (h2 n) (hS n) (hZ _) (hb n)).2.trans
      (add_le_add le_rfl (hK n))
  exact fun n ↦ ⟨h2 n, uniform_recursion (z := fun j ↦ lpNorm (Z j) 2 μ) hq hstep n⟩

end
end MindFormal.A617Settling
