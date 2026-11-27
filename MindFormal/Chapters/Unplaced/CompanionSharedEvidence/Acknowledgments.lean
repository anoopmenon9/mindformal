import MindFormal.Tools.CompanionSharedEvidence.Acknowledgments
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open Set A630NativeMargins A640SharedReports.RecordGraph

/-- The positive-support acknowledgment comparison has one connected support
component at every finite depth. At terminal world m, delivery is known to
depth m-1 but not m, and nowhere is it common knowledge. This is the email
game's information obstruction only; it asserts no equilibrium or native
payoff solution. Supplied proof steps: none. -/
@[clause "19.14" 8]
theorem result_19_14_8 (m : ℕ) (positive : 0 < m) :
    (∀ x y, common (ackPartition m) x y) ∧
    (⟨m,by omega⟩ : Fin (m+1)) ∈ knowledge (ackPartition m) (delivered m) (m-1) ∧
    (⟨m,by omega⟩ : Fin (m+1)) ∉ knowledge (ackPartition m) (delivered m) m ∧
    commonKnowledge (ackPartition m) (delivered m) = ∅ :=
  ack_information_obstruction m positive

end
end MindFormal.CompanionSharedEvidence
