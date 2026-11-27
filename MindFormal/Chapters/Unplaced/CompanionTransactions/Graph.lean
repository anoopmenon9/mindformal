import MindFormal.Tools.CompanionTransactions.AbsorbingGraph
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section

/-- 17.1.2. A supplied finite effective autonomous quotient retains the
complete-history acceptance mark and intertwines every actual update. Its
explicit Boolean orbit search decides acceptance; if acceptance is possible,
it occurs before the number of quotient states, before a repetition can add
a new state. No finite closure or deterministic autonomy is inferred. -/
@[clause "17.1" 2]
theorem result_17_1_2 {H Q : Type*} [Fintype Q]
    {advance : H → H} {accept : Set H}
    (C : DeterministicCertificate H Q advance accept) (h : H) :
    (orbitDecision C.step C.marked (C.read h) = true ↔
      ∃ n : ℕ, advance^[n] h ∈ accept) ∧
    ((∃ n : ℕ, advance^[n] h ∈ accept) ↔
      ∃ n < Fintype.card Q, advance^[n] h ∈ accept) := C.decides h

end
end MindFormal.CompanionTransactions
