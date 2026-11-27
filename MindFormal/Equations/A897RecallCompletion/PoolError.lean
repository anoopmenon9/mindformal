import MindFormal.Equations.TargetLipschitz
import MindFormal.Tools.A897RecallCompletion.CreditDrive

set_option linter.style.header false
set_option linter.style.longLine false

/-! Source 24.2's full-pool target error, from component input errors.
Both pools contain the candidate itself; no independent memory pool is
introduced. Every other assigned numeral stays inside the component bill. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open scoped BigOperators

theorem list_full_pool_error {C : Type*} [Fintype C] [DecidableEq C]
    {σ g S B K p dT : ℝ} (J Jcmp : C → ℝ) (i : C)
    (hσ : 0 < σ) (hJ : ∀ l, 0 ≤ J l) (hcmp : ∀ l, 0 ≤ Jcmp l)
    (hown : Jcmp i = B + K * p)
    (hother : σ + ∑ l ∈ Finset.univ.erase i, Jcmp l = S)
    (hprice : (1 / σ) * ∑ l, |J l - Jcmp l| ≤ dT) :
    |normalizedTarget σ g J i - max ((B + K * p) / (S + B + K * p) - g) 0| ≤ dT := by
  have hp : pool σ Jcmp = S + B + K * p := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hown]
    linarith
  have he : normalizedTarget σ g Jcmp i =
      max ((B + K * p) / (S + B + K * p) - g) 0 := by
    simp only [normalizedTarget, hp, hown]
  rw [← he]
  exact (normalizedTarget_lipschitz hσ J Jcmp hJ hcmp i).trans hprice

end
end MindFormal.A897RecallCompletion
