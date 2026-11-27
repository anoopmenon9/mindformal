import MindFormal.Run.ComparisonRace
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- TX1.10: the accepting output is the actual first native act, with its
time bracket, on mass at least one minus the complete coefficient-box bill.
The window tests use the independently computed reference and test every
enabled output, including outputs outside the offered pair. -/
theorem acceptance_certificate_own {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} {C : LoadComparison B} (R : OutputComparison C)
    (hH : H ≤ E.horizon) (accept : Fin N) {L U : ℝ}
    (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (hw : E.mind.reads.outputs accept = true)
    (before : ∀ t ∈ Ico (0 : ℝ) L, ∀ j, E.mind.reads.outputs j = true →
      R.score t j + R.error t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ R.score U accept - R.error U accept)
    (dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ accept → E.mind.reads.outputs j = true →
      R.score t j + R.error t j < R.score t accept - R.error t accept) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc L U, E.supportRecord H false 0 ω = (t, Sum.inl accept)} :=
  R.first_probability hH accept hL hLU hU hw before qualifies dominates

end
end MindFormal.Transactions
