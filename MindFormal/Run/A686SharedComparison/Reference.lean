import MindFormal.Run.A686SharedComparison.ScoredProtocol

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory A640SharedReports
open scoped NNReal ENNReal

/-- Printed uniform comparison holds, on one protocol's own full carriers.
The target discrepancy is not a field: it is derived from these actual
transition/complete-mark rows and invariant/free-mass conditions. -/
structure ReferenceComparison {D : NativeSetting} (S : ScoredProtocol D) where
  transition : Kernel D.X D.X
  [transition_markov : IsMarkovKernel transition]
  mark : Kernel D.X D.Record
  [mark_markov : IsMarkovKernel mark]
  π : Measure D.X
  ν : Measure D.X
  [probability : IsProbabilityMeasure π]
  [reference_probability : IsProbabilityMeasure ν]
  invariant : transition ∘ₘ π = π
  χ : ℝ
  positive_χ : 0 < χ
  χ_le_one : χ ≤ 1
  minor : ∀ x, ENNReal.ofReal χ • ν ≤ transition x
  εP : ℝ
  εK : ℝ
  transition_error : ∀ x, Page.totalVariation (S.p.transition S.E x) (transition x) ≤ εP
  mark_error : ∀ x, Page.totalVariation (S.p.kernel S.E x) (mark x) ≤ εK
  d : ℝ
  positive_d : 0 < d
  actual_free : d ≤ S.markedLaw.real (recordFree S.p)
  reference_free : d ≤ (mark ∘ₘ π).real (recordFree S.p)

attribute [instance] ReferenceComparison.transition_markov ReferenceComparison.mark_markov
  ReferenceComparison.probability ReferenceComparison.reference_probability

namespace ReferenceComparison
variable {D : NativeSetting} {S : ScoredProtocol D} (R : ReferenceComparison S)

def markedLaw : Measure D.Record := R.mark ∘ₘ R.π
instance markedLaw_probability : IsProbabilityMeasure R.markedLaw := inferInstanceAs
  (IsProbabilityMeasure (R.mark ∘ₘ R.π))

def freeLaw : Measure D.Record := cond R.markedLaw (recordFree S.p)
def scoredLaw : Measure ℝ := R.freeLaw.map S.score
def q : ℝ := ∫ z, z ∂ R.scoredLaw

theorem q_eq : R.q = ∫ r, S.score r ∂ R.freeLaw :=
  integral_map S.measurable_score.aemeasurable measurable_id.aestronglyMeasurable

instance freeLaw_probability : IsProbabilityMeasure R.freeLaw := by
  have hp := R.positive_d.trans_le R.reference_free
  have hn : R.markedLaw (recordFree S.p) ≠ 0 := by
    intro h
    change 0 < R.markedLaw.real (recordFree S.p) at hp
    simp [measureReal_def, h] at hp
  exact cond_isProbabilityMeasure hn

instance scoredLaw_probability : IsProbabilityMeasure R.scoredLaw := inferInstanceAs
  (IsProbabilityMeasure (R.freeLaw.map S.score))

/-- The full marked-law allowance, capped at total variation one. -/
def Δ : ℝ := min 1 (R.εP / R.χ + R.εK)
/-- Free conditioning pays both protocol denominators. -/
def e : ℝ := min 1 (2 * R.Δ / R.d)
/-- Exact score oscillation, in the declared task units, times the paid
conditional TV allowance. There is no assumed discrepancy bound here. -/
def charge : ℝ := scoreOscillation S.score * R.e

/-- All three bounds are about the actual native and reference complete
laws of this pair and their own pushforward-score expectations. -/
def ErrorConclusion : Prop :=
  Page.totalVariation S.markedLaw R.markedLaw ≤ R.Δ ∧
  Page.totalVariation S.freeLaw R.freeLaw ≤ R.e ∧
  |S.q - R.q| ≤ R.charge

end ReferenceComparison
end
end MindFormal.A686SharedComparison
