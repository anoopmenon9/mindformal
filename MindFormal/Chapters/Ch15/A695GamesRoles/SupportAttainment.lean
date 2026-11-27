import MindTag
import MindFormal.Run.A695GamesRoles.EmptyRoute
import MindFormal.Chapters.Ch15.MarketComparisonMath.Redistribution

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory GroupsWorld MarketComparisonMath
open scoped NNReal

/-- W3.2's support and financing equalities do not implement a transfer or
native trade route. For any supplied whole-domain post-redistribution
comparison family with a support price, the same native record interface
admits the empty route, which leaves both ownership and cash unchanged.
This proves the limitation without asserting an affine native family. -/
@[clause "18.24" 6]
theorem result_18_24_6_L697
    {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {M n : Fin 2 → ℕ} {V Λ : Fin 2 → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (r : ObservedContinuation μ ℱ (Fin 2) M n V Λ J)
    {State : Fin 2 → Type*} (F : Redistribution State) (price t1 t2 : ℝ)
    (supported : F.supports price t1 t2) :
    (price ∈ F.admissible ∧ t1 = F.d - price ∧ t2 = price - F.d ∧
      F.cutoff 0 price ≤ price ∧ price ≤ F.cutoff 1 price) ∧
    ∃ P : A595Trade.Protocol r,
      (∀ ω, (P.initial ω).holders = {0}) ∧
      (∀ m ω, P.holdings m ω ≠ ({1} : Finset ℕ) ∧
        (P.state m ω).cash = ![F.m1, F.m2] ∧
        ∀ i, 0 ≤ (P.state m ω).cash i) := by
  refine ⟨(redistribution_support_iff F price t1 t2).mp supported, ?_⟩
  exact support_does_not_execute r ![F.m1,F.m2]
    (fun i ↦ by fin_cases i <;> simp [F.initial_cash1, F.initial_cash2])

end
end MindFormal.A695GamesRoles
