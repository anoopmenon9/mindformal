import MindFormal.Chapters.Ch13.A617Choice.Prospect
import MindFormal.Chapters.Ch13.A617Choice.Variation
import MindFormal.Chapters.Ch13.A617Choice.FiniteIncidence
import MindFormal.Chapters.Ch13.A617Choice.Encounter
import MindFormal.Chapters.Ch13.A617Choice.MissingEvent
import MindFormal.Run.A617Choice.MissingTerms
import MindFormal.Chapters.Ch13.EncounterIncidence.Comparison
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {a : A} {H : ℝ≥0}

/-- 16.26.1: the three routes retain their distinct printed holds.
DW6.1 is an exact endogenous finite path identity on the original rows;
DW6.2 retains each kind's temporal kernel. The existing stationary
specialization has its actual joint moments, true martingale increments,
gain-weighted II and covariance terms, not an asserted invariant law.
The alternative current-description route has exact D4, the full forecast
residual and the independently calibrated native race on one F1 event.
The entire affine comparison proposition includes clipping, one-sided
zero presences, matched-presence crossing, opposite conditional-presence
ratios at the same interior probability and weight, and the exact ratio
threshold. The symmetric complement sum is one. Hence no unconditional
sign or frequency-only decision coefficient is supplied; no new gamble
experience, shared scale or residual cancellation is inferred. -/
@[clause "16.26" 1]
theorem result_16_26_1_L621 (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) :
    Proven (result_16_26_2_L621 E) ∧ Proven (result_16_26_3_L621 E) ∧
    Proven (result_16_26_4_L621 E) ∧ Proven (result_16_17_8_L621 E) ∧
    DescriptionConclusion T D ∧ Proven (@EncounterIncidence.affine_comparison) ∧
    Proven (@EncounterIncidence.complement_ratio) :=
  ⟨result_16_26_2_L621 E, result_16_26_3_L621 E, result_16_26_4_L621 E,
    result_16_17_8_L621 E, description_conclusion T D,
    @EncounterIncidence.affine_comparison, @EncounterIncidence.complement_ratio⟩

/-- 16.26.10: absence deletes only event-specific delivery in the exact
finite native formula; every other term remains, including the adapted
original innovation. A nonzero entering bank persists for a positive
time by actual path continuity. Current semantic recruitment and its
native local response retain all independent calibration conditions.
At the same probability and interior described weight the explicit
positive conditional-presence ratios give both signs of the comparison;
equal frequencies therefore do not identify the complete coefficient.
No sampling independence, zero noise mean or absence of prior learning
is inferred from the missing-event statement. -/
@[clause "16.26" 10]
theorem result_16_26_10_L621 (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) :
    Proven (native_absent_delivery E) ∧ Proven (native_prior_persists E) ∧
    Proven (result_16_26_4_L621 E) ∧ DescriptionConclusion T D ∧
    Proven (@EncounterIncidence.opposite_gaps) :=
  ⟨native_absent_delivery E, native_prior_persists E, result_16_26_4_L621 E,
    description_conclusion T D, @EncounterIncidence.opposite_gaps⟩

end
end MindFormal.A617Choice
