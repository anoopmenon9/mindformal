import MindTag
import MindFormal.Tools.A640SharedReports.TeachingCost

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open MeasureTheory
open scoped BigOperators

/-- KM1.17 cost. P: the declared actual lessons, source V marks, directed
deliveries, primary delivery vectors and delayed/displaced task reads.
H: the task's explicit utility calibration of those measured quantities.
Steps: none. C: exposure is the displayed sum, all other units remain
separate in the account, and teaching improves calibrated net task utility
exactly when actual task improvement exceeds its calibrated cost. A
reference gap transfers only after BOTH complete native error charges.
Neither an acquired bank nor successful message is assumed here. -/
@[clause "19.28" 51]
theorem result_19_28_51_L642 {I V S D:Type*} [Fintype I]
    (lessons:I→ℕ) (duration:I→ℝ) (acts:Finset S) (deliveries:Finset D)
    (κ:I→ℝ→V→ℝ) (H delayed displaced:ℝ)
    (calibrate:TeachingAccount I V→ℝ) (before after:ℝ) :
    let account:=teachingAccount lessons duration acts deliveries κ H delayed displaced
    account.exposed=(∑ i,(lessons i:ℝ)*duration i) ∧
    account.sourceActs=acts.card ∧ account.deliveries=deliveries.card ∧
    account.primary=(fun i v ↦ ∫ t in (0:ℝ)..H,κ i t v) ∧
    account.delayed=delayed ∧ account.displaced=displaced ∧
    (-after-calibrate account > -before ↔ before-after > calibrate account) ∧
    (∀ referenceBefore referenceAfter errorBefore errorAfter:ℝ,
      |before-referenceBefore| ≤ errorBefore → |after-referenceAfter| ≤ errorAfter →
      calibrate account+errorBefore+errorAfter < referenceBefore-referenceAfter →
        -after-calibrate account > -before) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,teaching_benefit_iff _ _ _,?_⟩
  intro referenceBefore referenceAfter errorBefore errorAfter hb ha gap
  exact teaching_benefit_transfer hb ha gap

end
end MindFormal.A640SharedReports
