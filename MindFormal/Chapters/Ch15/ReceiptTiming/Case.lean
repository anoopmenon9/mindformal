import MindFormal.Example.ReceiptTiming.Complete
import MindFormal.Chapters.Ch15.ReceiptTiming.Laws

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open MeasureTheory

/-- Exact receipt totals, time means and time variances. Only the two
variable arms have variance 9/100; the separate steady control has zero. -/
def ReceiptStatistics : Prop :=
  (∀ arm : Arm,
    (∫ t in (0:ℝ)..10,mainReward arm t)=5 ∧
    (1/10:ℝ)*(∫ t in (0:ℝ)..10,mainReward arm t)=1/2 ∧
    (1/10:ℝ)*(∫ t in (0:ℝ)..10,(mainReward arm t-1/2)^2)=
      (if arm=.steady then 0 else 9/100) ∧
    ∀ t,mainDelivery arm t 1=1/100) ∧
  (∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*mainReward .steady t)=
    5/4*(1-Real.exp (-8/5)) ∧
  (∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*mainReward .lateGood t)=
    5/4*(1-Real.exp (-8/5))+referenceShift ∧
  (∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*mainReward .lateBad t)=
    5/4*(1-Real.exp (-8/5))-referenceShift

theorem receipt_statistics : ReceiptStatistics := by
  refine ⟨?_,reward_integrals⟩
  intro arm
  exact ⟨main_total arm,main_mean arm,main_variance arm,fun _ ↦ rfl⟩

end
end MindFormal.ReceiptTiming
