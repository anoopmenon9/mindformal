import MindFormal.Equations.CompanionTransactions.Coefficients

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open scoped BigOperators

/-- Shared-horizon, shared-element III contrast. The shared surprise is
the full primary/trace-change/discount residual, not a content-local error. -/
theorem value_projection {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (ell : C → ℝ) (b : Fin n) (a : T) :
    (∑ i, ell i * assembledDrift d u q s (.inr (.inr (.inl (i,b,a))))) =
      (∑ i, ell i * d.presence (mindTrace s i)) * d.η b *
        d.response (assembledResidual d u s a) b := by
  simp_rw [CompanionFoundations.value_drift, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end MindFormal.CompanionTransactions
