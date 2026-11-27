import MindFormal.Example.A705SupportChoices.FiveDataU0
import MindFormal.Example.A705SupportChoices.FiveDataU1
import MindFormal.Example.A705SupportChoices.FiveDataU2
import MindFormal.Example.A705SupportChoices.FiveDataU3
import MindFormal.Example.A705SupportChoices.FiveDataU4
import MindFormal.Example.A705SupportChoices.FiveDataS0
import MindFormal.Example.A705SupportChoices.FiveDataS1
import MindFormal.Example.A705SupportChoices.FiveDataS2
import MindFormal.Example.A705SupportChoices.FiveDataS3
import MindFormal.Example.A705SupportChoices.FiveDataS4

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: the ten checked cases, one for each preparation (seeded or not) and number of
partners committed to the new act. -/

namespace MindFormal.A705SupportChoices

/-- The checked case of a preparation. -/
def caseOf : Bool → ℕ → CaseData
  | false, 0 => caseU0
  | false, 1 => caseU1
  | false, 2 => caseU2
  | false, 3 => caseU3
  | false, 4 => caseU4
  | true, 0 => caseS0
  | true, 1 => caseS1
  | true, 2 => caseS2
  | true, 3 => caseS3
  | true, 4 => caseS4
  | _, _ => caseU0

theorem caseOf_ok (seed : Bool) {k : ℕ} (hk : k ≤ 4) : CaseOK seed k (caseOf seed k) := by
  interval_cases k <;> cases seed
  · exact caseU0_ok
  · exact caseS0_ok
  · exact caseU1_ok
  · exact caseS1_ok
  · exact caseU2_ok
  · exact caseS2_ok
  · exact caseU3_ok
  · exact caseS3_ok
  · exact caseU4_ok
  · exact caseS4_ok

end MindFormal.A705SupportChoices
