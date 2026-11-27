import MindFormal.Run.CompanionSocial.Stationarity
import MindFormal.Run.GroupsWorld.FiniteComposition

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld

/-- The iterated law is on a supplied COMPLETE sufficient state and the
same homogeneous transition kernel at every epoch. Its constant one-time
marginals are equivalent to the full invariant-measure equation. -/
theorem stationary_history {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (μ : Measure S) :
    (∀ n, iteratedHistoryLaw μ (fun _ ↦ P) n = μ) ↔ P ∘ₘ μ = μ := by
  constructor
  · intro h
    exact h 1
  · intro h n
    induction n with
    | zero => rfl
    | succ n ih =>
      change P ∘ₘ iteratedHistoryLaw μ (fun _ ↦ P) n = μ
      rw [ih, h]

/-- The explicitly time-indexed alternative: consistent full-state
marginals propagate by the actual (potentially inhomogeneous) kernels. -/
theorem indexed_history {S : Type*} [MeasurableSpace S]
    (P : ℕ → Kernel S S) (μ : ℕ → Measure S)
    (consistent : ∀ n, P n ∘ₘ μ n = μ (n + 1)) (n : ℕ) :
    iteratedHistoryLaw (μ 0) P n = μ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P n ∘ₘ iteratedHistoryLaw (μ 0) P n = μ (n+1)
    rw [ih, consistent]

end
end MindFormal.CompanionTransactions
