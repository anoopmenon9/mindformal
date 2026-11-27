import MindFormal.Tools.A595Trade.Stages

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Success through n includes every previous stage, rather than just
the latest stage or a marginal success probability. -/
def survived {Ω : Type*} (success : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => univ
  | n+1 => survived success n ∩ success n

theorem serial_survival {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (success : ℕ → Set Ω)
    (past : ℕ → MeasurableSpace Ω) (p : ℕ → ℝ)
    (hsub : ∀ n, past n ≤ mΩ)
    (hknown : ∀ n, MeasurableSet[past n] (survived success n))
    (hmeas : ∀ n, MeasurableSet[mΩ] (success n))
    (hp : ∀ n, 0 ≤ p n)
    (hconditional : ∀ n, ∀ᵐ ω ∂μ, ω ∈ survived success n →
      p n ≤ μ[(success n).indicator (1 : Ω → ℝ) | past n] ω) :
    ∀ n, (∏ j ∈ Finset.range n, p j) ≤ μ.real (survived success n) := by
  intro n
  induction n with
  | zero => simp [survived]
  | succ n ih =>
    have h := A595Trade.conditional_stage_lower (past n) (hsub n)
      (hknown n) (hmeas n) (hconditional n)
    rw [Finset.prod_range_succ]
    exact (mul_le_mul_of_nonneg_right ih (hp n)).trans (by
      simpa only [survived, mul_comm] using h)

end
end MindFormal.A630NativeMargins
