import MindFormal.Tools.CompanionTransactions.MarketMath

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open MeasureTheory

def signedMark (b : Bool) : ℝ := if b then 1 else -1

theorem signedMark_means :
    (∫ b, signedMark b ∂fairPriceCoin) = 0 ∧
    (∫ b, -signedMark b ∂fairPriceCoin) = 0 ∧
    (∫ _ : Bool, (0 : ℝ) ∂fairPriceCoin) = 0 := by
  simp only [fairPrice_integral]
  norm_num [signedMark]

theorem signedMark_laws :
    fairPriceCoin.map signedMark ≠ fairPriceCoin.map (fun _ : Bool ↦ (0 : ℝ)) := by
  intro he
  have he := congrArg (fun μ : Measure ℝ ↦ μ {0}) he
  rw [Measure.map_apply (measurable_of_countable signedMark) (measurableSet_singleton 0),
    Measure.map_apply measurable_const (measurableSet_singleton 0)] at he
  have hz : signedMark ⁻¹' {0} = ∅ := by
    ext b
    cases b <;> norm_num [signedMark]
  have hzero : (fun _ : Bool ↦ (0 : ℝ)) ⁻¹' {0} = Set.univ := by ext b; simp
  rw [hz, measure_empty, hzero, measure_univ] at he
  exact zero_ne_one he

/-- Identical individual means (indeed identical individual marginal
distributions) permit opposite joint product welfare comparisons. -/
theorem signedMark_joint :
    (∫ b, signedMark b * signedMark b ∂fairPriceCoin) = 1 ∧
    (∫ b, signedMark b * (-signedMark b) ∂fairPriceCoin) = -1 := by
  simp only [fairPrice_integral]
  norm_num [signedMark]

end
end MindFormal.CompanionTransactions
