import MindFormal.Tools.A617Settling.BlockMoments
set_option linter.style.header false

/-! Iterating the conditional block contraction. The moment conclusion
is derived from the entering L2 preparation and actual one-block bounds. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem uniform_block_moments (past : ℕ → MeasurableSpace Ω)
    (hpast : ∀ n, past n ≤ mΩ) (Z A S : ℕ → Ω → ℝ)
    (hZ : ∀ n, Measurable[past n] (Z n)) (hZ0 : MemLp (Z 0) 2 μ)
    (hA : ∀ n, @Measurable Ω ℝ mΩ inferInstance (A n))
    (hS : ∀ n, MemLp (S n) 2 μ)
    (hArange : ∀ n, ∀ᵐ ω ∂μ, A n ω ∈ Icc (0 : ℝ) 1)
    {γ K : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1)
    (hc : ∀ n, μ[fun ω ↦ A n ω ^ 2 | past n] ≤ᵐ[μ] fun _ ↦ γ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |Z (n + 1) ω| ≤ A n ω * Z n ω + S n ω)
    (hK : ∀ n, lpNorm (S n) 2 μ ≤ K) :
    ∀ n, MemLp (Z n) 2 μ ∧ lpNorm (Z n) 2 μ ≤
      max (lpNorm (Z 0) 2 μ) (K / (1 - Real.sqrt γ)) := by
  let : MeasurableSpace Ω := mΩ
  have hroot : Real.sqrt γ ∈ Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    nlinarith only [Real.sq_sqrt hγ.1, Real.sqrt_nonneg γ, hγ.2]
  have h2 : ∀ n, MemLp (Z n) 2 μ := by
    intro n
    induction n with
    | zero => exact hZ0
    | succ n ih =>
      exact (@lpNorm_step Ω mΩ μ _ (past n) (hpast n) (Z n) (Z (n + 1))
        (A n) (S n) (hZ n) ih ((hZ (n + 1)).mono (hpast _) le_rfl)
        (hA n) (hS n) (hArange n) γ K hγ.1 (hc n) (hb n) (hK n)).1
  have hstep n : lpNorm (Z (n + 1)) 2 μ ≤ Real.sqrt γ * lpNorm (Z n) 2 μ + K :=
    (@lpNorm_step Ω mΩ μ _ (past n) (hpast n) (Z n) (Z (n + 1))
      (A n) (S n) (hZ n) (h2 n) ((hZ (n + 1)).mono (hpast _) le_rfl)
      (hA n) (hS n) (hArange n) γ K hγ.1 (hc n) (hb n) (hK n)).2
  exact fun n ↦ ⟨h2 n, uniform_recursion (z := fun n ↦ lpNorm (Z n) 2 μ) hroot hstep n⟩

end
end MindFormal.A617Settling
