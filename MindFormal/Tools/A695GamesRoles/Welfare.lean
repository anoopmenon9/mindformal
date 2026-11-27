import MindFormal.Tools.MarketComparisonMath.Welfare

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MarketComparisonMath
open scoped BigOperators
attribute [local instance] Classical.decEq

/-- PM3.4 sums resource costs, never interpersonal utilities. -/
theorem strict_resource_surplus {Trader Good : Type*} [Fintype Trader] [Fintype Good]
    (D : Trader → Set (Good → ℝ)) (endowment : Trader → Good → ℝ)
    (p : ResourcePrices Good) (allocation : ResourceAllocation D endowment)
    (deficit : Trader → ℝ) (j : Trader) (surplus : ℝ)
    (strict : (∑ l, deficit l) < surplus)
    (costs : ∀ l, (if l = j then surplus else 0) - deficit l ≤
      resourceCost p (allocation.bundle l) - resourceCost p (endowment l)) : False := by
  classical
  have hs := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) ↦ costs l)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  have hf := feasible_cost_bound D endowment p allocation
  linarith

/-- W1.5 retains a separate allowance in each person's declared units. -/
theorem endpoint_efficiency_allowance {Trader Allocation : Type*}
    (feasible : Set Allocation) (candidate : Allocation)
    (entering endpoint : Trader → Allocation → ℝ) (error : Trader → ℝ)
    (efficient : ¬ ∃ alternative ∈ feasible,
      (∀ a, endpoint a candidate ≤ endpoint a alternative) ∧
        ∃ a, endpoint a candidate < endpoint a alternative)
    (uniform : ∀ alternative ∈ feasible, ∀ a,
      entering a alternative - entering a candidate - error a ≤
        endpoint a alternative - endpoint a candidate) :
    ¬ ∃ alternative ∈ feasible,
      (∀ a, error a ≤ entering a alternative - entering a candidate) ∧
        ∃ a, error a < entering a alternative - entering a candidate := by
  rintro ⟨alternative, hf, hw, a, hs⟩
  apply efficient
  refine ⟨alternative, hf, fun b ↦ ?_, a, ?_⟩
  · linarith [uniform alternative hf b, hw b]
  · linarith [uniform alternative hf a]

end
end MindFormal.A695GamesRoles
