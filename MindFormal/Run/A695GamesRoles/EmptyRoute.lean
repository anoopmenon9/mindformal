import MindFormal.Run.A595Trade.Protocol

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory GroupsWorld A595Trade
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {M n : Fin 2 → ℕ} {V Λ : Fin 2 → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Empty public offers consume the same complete native action histories.
An algebraic supporting price creates no public ticket or cash transfer. -/
def emptyRoute (r : ObservedContinuation μ ℱ (Fin 2) M n V Λ J)
    (cash : Fin 2 → ℝ) : A595Trade.Protocol r where
  initial _ := ⟨{0}, by intro i hi; simp only [Finset.mem_singleton] at hi; subst i; decide,
    cash⟩
  cut m _ := m
  cut_increasing _ := by
    intro i j hij
    change (i : ℝ≥0) < (j : ℝ≥0)
    exact_mod_cast hij
  book _ _ := []

theorem empty_route_state (r : ObservedContinuation μ ℱ (Fin 2) M n V Λ J)
    (cash : Fin 2 → ℝ) (m : ℕ) (ω : Ω) :
    (emptyRoute r cash).state m ω = (emptyRoute r cash).initial ω := by
  induction m with
  | zero => rfl
  | succ m ih => simpa only [A595Trade.Protocol.state, emptyRoute, Ticket.run,
      List.foldl_nil] using ih

/-- A support certificate can coexist with an actual route which never
transfers the unit or any money. The counterexample works for every native
continuation and every cash vector, without fabricating an affine learner. -/
theorem support_does_not_execute (r : ObservedContinuation μ ℱ (Fin 2) M n V Λ J)
    (cash : Fin 2 → ℝ) (nonnegative : ∀ i, 0 ≤ cash i) :
    ∃ P : A595Trade.Protocol r,
      (∀ ω, (P.initial ω).holders = {0}) ∧
      (∀ m ω, P.holdings m ω ≠ ({1} : Finset ℕ) ∧
        (P.state m ω).cash = cash ∧ ∀ i, 0 ≤ (P.state m ω).cash i) := by
  refine ⟨emptyRoute r cash, fun _ ↦ rfl, ?_⟩
  intro m ω
  rw [A595Trade.Protocol.holdings, empty_route_state]
  change ({0} : Finset ℕ) ≠ {1} ∧ cash = cash ∧ ∀ i, 0 ≤ cash i
  exact ⟨by decide, rfl, nonnegative⟩

end
end MindFormal.A695GamesRoles
