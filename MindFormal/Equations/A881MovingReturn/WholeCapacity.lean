import MindFormal.Equations.CompanionSearch.Pool
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open scoped BigOperators

/-- The capacity count concerns target/rest comparisons with a quantified
error. It is not asserted for arbitrary transient noisy activity. -/
theorem whole_capacity {I : Type*} [Fintype I] (σ g : ℝ) (J x : I → ℝ)
    (hσ : 0 < σ) (hJ : ∀ i, 0 ≤ J i) (S : Finset I) {α ε : ℝ}
    (hε : ε < α) (herr : ∀ i ∈ S, |x i - normalizedTarget σ g J i| ≤ ε)
    (haware : ∀ i ∈ S, α ≤ x i) : (S.card : ℝ) * (g + α - ε) < 1 := by
  have hlo (i) (hi : i ∈ S) : α - ε ≤ normalizedTarget σ g J i := by
    linarith [(abs_le.mp (herr i hi)).2, haware i hi]
  have hp := CompanionSearch.positive_pool_ceiling σ g J hσ hJ S
    (fun i hi => (sub_pos.mpr hε).trans_le (hlo i hi))
  have hs : (S.card : ℝ) * (α - ε) ≤ ∑ i ∈ S, normalizedTarget σ g J i := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hlo
  nlinarith

end
end MindFormal.A881MovingReturn
