import MindFormal.Chapters.Ch17.A686SharedComparison.SettledParts

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A640SharedReports
open scoped NNReal ENNReal

/-- OM1.4 is a conditional assertion about a family of actual complete
native protocols on the same retained carrier. The derivatives below are
uniform derivatives of the complete score/free rows and the transition
applied to the constructed Poisson solution, with the printed bounded-read
convergence of the invariant measures. No derivative or sign is assumed for q. -/
def DifferentiableConclusion (D : NativeSetting) : Prop :=
  ∀ (T : ℝ → ScoredProtocol D) (a : ℝ) (ν : Measure D.X) [IsProbabilityMeasure ν]
    (ε : ℝ≥0∞), ε ≤ 1 → ε ≠ 0 → ∀ m : ℕ, 0 < m →
      (∀ x, ε • ν ≤ MinorizedInvariant.power ((T a).p.transition (T a).E) m x) →
      VaryingProbability.ReadsTendsto (fun t ↦ (T t).π) (T a).π (𝓝[≠] a) →
      ∀ (dG dw dKH : D.X → ℝ), Measurable dG → Measurable dw → Measurable dKH →
        ∀ DG Dw DK : ℝ, (∀ x, ‖dG x‖ ≤ DG) → (∀ x, ‖dw x‖ ≤ Dw) → (∀ x, ‖dKH x‖ ≤ DK) →
          TendstoUniformly
            (fun t x ↦ (scoreRow (T t).E (T t).p (T t).score x -
              scoreRow (T a).E (T a).p (T a).score x) / (t - a)) dG (𝓝[≠] a) →
          TendstoUniformly
            (fun t x ↦ (freeRow (T t).E (T t).p x - freeRow (T a).E (T a).p x) / (t - a))
              dw (𝓝[≠] a) →
          (let H := KernelPoisson.solution ((T a).p.transition (T a).E)
              (fun x ↦ scoreRow (T a).E (T a).p (T a).score x -
                (T a).q * freeRow (T a).E (T a).p x)
           TendstoUniformly (fun t x ↦
             ((∫ y, H y ∂(T t).p.transition (T t).E x) -
               (∫ y, H y ∂(T a).p.transition (T a).E x)) / (t - a)) dKH (𝓝[≠] a)) →
          HasDerivAt (fun t ↦ (T t).q)
            ((∫ x, dG x - (T a).q * dw x + dKH x ∂(T a).π) /
              (∫ x, freeRow (T a).E (T a).p x ∂(T a).π)) a

theorem differentiable_conclusion (D : NativeSetting) : DifferentiableConclusion D := by
  intro T a ν hν ε hε hpos m hm minor converges dG dw dKH hdG hdw hdKH DG Dw DK bdG bdw bdKH derG derw derK
  have h := KernelPoisson.freeRatio_derivative
    (fun t ↦ (T t).p.transition (T t).E) (fun t ↦ (T t).π) a (T a).invariant
    (Eventually.of_forall (fun t ↦ (T t).invariant)) ν ε hε hpos m hm minor
    (fun t ↦ scoreRow (T t).E (T t).p (T t).score) (fun t ↦ freeRow (T t).E (T t).p)
    (fun t ↦ scoreRow_measurable (T t).E (T t).p (T t).score (T t).measurable_score)
    (fun t ↦ freeRow_measurable (T t).E (T t).p)
    (fun t ↦ (T t).C) (fun _ ↦ 1)
    (fun t ↦ scoreRow_bound (T t).E (T t).p (T t).score (T t).nonnegative_C (T t).bound)
    (fun t ↦ freeRow_bound (T t).E (T t).p) (T a).positive_free
    (Eventually.of_forall (fun t ↦ (T t).positive_free)) converges
    dG dw dKH hdG hdw hdKH DG Dw DK bdG bdw bdKH derG derw
    (by simpa only [ScoredProtocol.q_ratio] using derK)
  simpa only [ScoredProtocol.q_ratio] using h

end
end MindFormal.A686SharedComparison
