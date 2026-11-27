import MindFormal.Tools.MarketComparisonMath.Variance

set_option linter.style.header false

namespace MindFormal.A695GamesRoles
noncomputable section
open MarketComparisonMath

/-- Strict seller and buyer orders accept two numerical prices. -/
def strictPriceGrid : Fin 2 → ℝ := ![1, 3]

theorem strict_price_dispersion :
    (∀ i, 0 < strictPriceGrid i ∧ strictPriceGrid i < 4) ∧
      priceVariance (acceptedProbability (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
        strictPriceGrid = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [strictPriceGrid]
  · norm_num [priceVariance, priceMean, acceptedProbability,
      strictPriceGrid, Fin.sum_univ_two]

end
end MindFormal.A695GamesRoles
