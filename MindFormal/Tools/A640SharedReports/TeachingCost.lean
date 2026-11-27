import MindFormal.Tools.A640SharedReports.RiskTransfer

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Physical accounting in its original units. The calibrated utility is
a separate declared read of this vector; counts are of the actual marks
and deliveries in the specified lessons and required paths. -/
structure TeachingAccount (I V:Type*) where
  exposed : ℝ
  sourceActs : ℕ
  deliveries : ℕ
  primary : I→V→ℝ
  delayed : ℝ
  displaced : ℝ

/-- Construct the account from the declared measured schedule. Nothing
converts a primary vector or act count into task loss before calibration. -/
def teachingAccount {I V S D:Type*} [Fintype I]
    (lessons:I→ℕ) (duration:I→ℝ) (acts:Finset S) (deliveries:Finset D)
    (κ:I→ℝ→V→ℝ) (H delayed displaced:ℝ) : TeachingAccount I V where
  exposed := ∑ i,(lessons i:ℝ)*duration i
  sourceActs := acts.card
  deliveries := deliveries.card
  primary := fun i v ↦ ∫ t in (0:ℝ)..H,κ i t v
  delayed := delayed
  displaced := displaced

theorem teaching_benefit_iff (before after cost:ℝ) :
    -after-cost > -before ↔ before-after > cost := by constructor <;> intro h <;> linarith

/-- A reference improvement transfers only after both full native error
allowances and the actual calibrated acquisition cost have been paid. -/
theorem teaching_benefit_transfer {before after referenceBefore referenceAfter
    errorBefore errorAfter cost:ℝ}
    (hb:|before-referenceBefore| ≤ errorBefore)
    (ha:|after-referenceAfter| ≤ errorAfter)
    (gap:cost+errorBefore+errorAfter < referenceBefore-referenceAfter) :
    -after-cost > -before := by
  linarith [(abs_le.mp hb).1,(abs_le.mp ha).2]

end
end MindFormal.A640SharedReports
