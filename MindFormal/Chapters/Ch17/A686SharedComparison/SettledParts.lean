import MindFormal.Run.A686SharedComparison.Reference
import MindFormal.Run.A686SharedComparison.Payoffs
import MindFormal.Chapters.Ch17.A640SharedReports.Settlement
import MindFormal.Chapters.Ch17.EquilibriumMap

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards.NativeRows A640SharedReports
open scoped NNReal ENNReal

namespace ScoredProtocol
variable {D : NativeSetting} (S : ScoredProtocol D)

/-- The accepted OM1.1 component, now applied to the expectation of the
actual scored pushforward, rather than an unassociated scalar. -/
theorem actual_ratio : S.q = KernelPoisson.freeRatio S.π
    (scoreRow S.E S.p S.score) (freeRow S.E S.p) :=
  S.q_eq.trans (result_19_28_37_settled_score_ratio_L642 S.E S.p S.π S.score
    S.measurable_score S.nonnegative_C S.bound)

/-- The conditional sufficient block-minorization branch is separate from
the general supplied-convergence branch. It identifies the constructed
invariant with the supplied actual regime and proves every initial-law score
limit; it does not strengthen all settled comparisons to this hypothesis. -/
def BlockConclusion : Prop :=
  ∀ (ν : Measure D.X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞), ε ≤ 1 → ε ≠ 0 →
    ∀ m : ℕ, 0 < m → (∀ x, ε • ν ≤ MinorizedInvariant.power (S.p.transition S.E) m x) →
      (∀ (π : Measure D.X) [IsProbabilityMeasure π], S.p.transition S.E ∘ₘ π = π → π = S.π) ∧
      ∀ (ζ : Measure D.X) [IsProbabilityMeasure ζ],
        Filter.Tendsto
          (fun n ↦ ∫ z, z ∂(cond
            (S.p.kernel S.E ∘ₘ MinorizedInvariant.iterate (S.p.transition S.E) ζ n)
              (recordFree S.p)).map S.score) Filter.atTop (nhds S.q)

theorem block_conclusion : S.BlockConclusion := by
  intro ν hν ε hε hpos m hm minor
  obtain ⟨π, hπ, hinv, huniq, hlim⟩ :=
    result_19_28_37_settled_score_limit_L642 S.E S.p ν ε hε hpos m hm minor
  have : IsProbabilityMeasure π := hπ
  have he : S.π = π := huniq S.π S.invariant
  rw [← he] at huniq hlim
  refine ⟨huniq, ?_⟩
  intro ζ hζ
  have h := hlim S.positive_free ζ S.score S.measurable_score S.C S.nonnegative_C S.bound
  change Filter.Tendsto _ Filter.atTop (nhds (∫ r, S.score r ∂S.freeLaw)) at h
  rw [← S.q_eq] at h
  apply h.congr
  intro n
  exact (integral_map S.measurable_score.aemeasurable measurable_id.aestronglyMeasurable).symm

/-- Same-ground/same-retained-carrier substitutions preserve direct mark
change, free reweighting and the future complete-encounter Poisson term. -/
def ResponseConclusion : Prop :=
  ∀ (S' : ScoredProtocol D) (ν : Measure D.X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞),
    ε ≤ 1 → ε ≠ 0 → ∀ m : ℕ, 0 < m →
      (∀ x, ε • ν ≤ MinorizedInvariant.power (S.p.transition S.E) m x) →
      let G := scoreRow S.E S.p S.score
      let G' := scoreRow S'.E S'.p S'.score
      let w := freeRow S.E S.p
      let w' := freeRow S'.E S'.p
      let h := KernelPoisson.solution (S.p.transition S.E) (fun x ↦ G x - S.q * w x)
      S'.q - S.q =
        (∫ x, (G' x - G x) - S.q * (w' x - w x) +
          ((∫ y, h y ∂S'.p.transition S'.E x) - (∫ y, h y ∂S.p.transition S.E x)) ∂S'.π) /
          (∫ x, w' x ∂S'.π)

theorem response_conclusion : S.ResponseConclusion := by
  intro S' ν hν ε hε hpos m hm minor
  have h := result_19_28_37_settled_score_response_L642 S.E S.p S'.E S'.p
    S.score S'.score S.measurable_score S'.measurable_score S.nonnegative_C S'.nonnegative_C
    S.bound S'.bound ν ε hε hpos m hm minor S.π S'.π S.invariant S'.invariant
    S.positive_free S'.positive_free
  dsimp only at h ⊢
  change (∫ r, S'.score r ∂S'.freeLaw) - (∫ r, S.score r ∂S.freeLaw) = _ at h
  rw [← S'.q_eq, ← S.q_eq, ← S.actual_ratio] at h
  exact h

end ScoredProtocol

namespace ReferenceComparison
variable {D : NativeSetting} {S : ScoredProtocol D} (R : ReferenceComparison S)

/-- Derive the discrepancy from the actual complete transition/mark rows,
their own invariants and both actual free denominators. All five old L642
components are reused in this assembly; no six unrelated reals are supplied. -/
theorem error_conclusion : R.ErrorConclusion := by
  have : Nonempty D.Record := nonempty_of_isProbabilityMeasure S.markedLaw
  obtain ⟨hr, bounds⟩ := score_range S.score S.bound
  have h := result_19_28_37_settled_score_error_L642 S.E S.p R.transition R.mark
    S.π R.π R.ν R.positive_χ R.χ_le_one R.minor R.transition_error R.mark_error
    S.invariant R.invariant R.positive_d R.actual_free R.reference_free
    S.score S.measurable_score hr bounds
  refine ⟨h.1, h.2.1, ?_⟩
  change |S.q - R.q| ≤ scoreOscillation S.score * min 1 (2 * min 1 (R.εP / R.χ + R.εK) / R.d)
  rw [S.q_eq, R.q_eq]
  exact h.2.2

end ReferenceComparison
end
end MindFormal.A686SharedComparison
