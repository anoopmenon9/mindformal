import MindFormal.Run.GroupEncounter
import MindFormal.Tools.FiniteEncounter
import MindFormal.Run.AdmittedSegmentBalance
set_option linter.style.header false

namespace MindFormal.Settled
noncomputable section
open MeasureTheory
open scoped BigOperators

/-- OM1.1's normalized free-encounter read, in a finite mark projection.
The parent law retains forced encounters and absent acts. An invariant
encounter occupation is a separate realization/settling hypothesis; applying
this to arbitrary finite encounters does not establish that hypothesis. -/
theorem free_encounter_read_finite_corner {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq C] (M : MarkedMass R) (free : R → Bool) (act : R → C)
    (positiveFree : 0 < M.accepted free) :
    (∀ c, 0 ≤ (∑ r, if free r ∧ act r = c then M.mass r else 0) / M.accepted free) ∧
      (∑ c, (∑ r, if free r ∧ act r = c then M.mass r else 0) / M.accepted free) = 1 :=
  M.accepted_price_normalized free act positiveFree

/-- OM1.1's normalization on a constructed current-state native segment.
There is no supplied transition. The entering law is explicit; this theorem
does not identify the segment chain with the original encounter process or
prove existence of an invariant law. OM1.3's supplied-matrix interface has
been removed; its finite algebra remains only in `Tools.FiniteEncounter`. -/
theorem free_read_current_segment {A : Type*} [Fintype A] [Nonempty A]
    {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
    [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
    {Memory Source R C : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    [Fintype C] [DecidableEq C]
    (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [IsProbabilityMeasure ν] (π : Measure P.State)
    [IsProbabilityMeasure π] (mark : P.Record → R) (hm : Measurable mark)
    (free : R → Bool) (act : R → C)
    (positiveFree : 0 < (P.markedLaw ν π mark hm).accepted free) :
    (∀ c, 0 ≤ (P.markedLaw ν π mark hm).price free act c) ∧
      (∑ c, (P.markedLaw ν π mark hm).price free act c) = 1 :=
  MarkedMass.accepted_price_normalized _ _ _ positiveFree

end
end MindFormal.Settled
