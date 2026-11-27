import MindFormal.Example.A699Shared.QuietScalar
import MindFormal.Tools.A699Shared.RaceLawPrice
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried AccessibleOutcome
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {N : ℕ}

def quietRate (P : Parameters) : ℝ≥0 := ⟨P.ν,by exact_mod_cast P.ν_pos.le⟩

theorem quietRate_pos (P : Parameters) : 0 < quietRate P := by
  change (0 : ℝ) < (P.ν : ℝ)
  exact_mod_cast P.ν_pos

/-- Absolute continuity for the full moving native activity family.
The reference law is derived by removing only the bounded target. All
writers, values and records remain in the original progressive target;
the native activities themselves are not assumed independent. -/
theorem quietActivity_change (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (concept : I ↪ Fin N) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ G.μ ∧ G.μ ≪ Q) ∧
      (∀ S : Set Ω, MeasurableSet S → |Q.real S - G.μ.real S| ≤
        Real.sqrt (Real.exp ((H : ℝ) * Fintype.card I * ((P.ν : ℝ) / e)^2) - 1)) ∧
      IdentDistrib (fun ω i ↦ quietActivity C P he G hG H ω (concept i))
        (fun ω i ↦ A699Shared.referencePath (quietRate P) e H
          (sourcePaths (groundSubfamily G (activitySource concept)) H ω i)) Q G.μ := by
  let := G.probability
  have ht : Progressive G.filtration
      (fun t ω i ↦ quietNativeTarget C P he G hG H t ω (concept i)) := by
    intro T
    exact (show Continuous (fun x : Fin N → ℝ ↦ fun i ↦ x (concept i)) by
      fun_prop).comp_stronglyMeasurable (quietNativeTarget_progressive C P he G hG H T)
  exact scalar_change_law (groundSubfamily G (activitySource concept)) (quietRate P) he H
    ht (fun t ω i ↦ quietNativeTarget_bounds C P he G hG H t ω (concept i)) _
    (Measurable.of_eval fun i ↦ quietActivity_measurable C P he G hG H (concept i))
    (.of_forall fun ω i ↦ quietActivity_zero C P he G hG H ω (concept i))
    (quietActivity_dynamics C P he G hG H concept)

omit [Fintype I] in
/-- Every finite tie between distinct first-awareness clocks is null,
including the common deadline. The no-arrival atom at infinity remains.
The activity bar is positive and the native start is plain zero. -/
theorem quietActivity_no_finite_ties {m : ℕ} (C : Calendar N) (P : Parameters)
    {e α : ℝ} (he : 0 < e) (hα : 0 < α)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (concept : Fin (m + 1) ↪ Fin N) :
    ∀ᵐ ω ∂G.μ, ∀ i j,
      compactFirstHit H.coe_nonneg α (quietActivity C P he G hG H ω (concept i)) ≤ H →
      compactFirstHit H.coe_nonneg α (quietActivity C P he G hG H ω (concept i)) =
        compactFirstHit H.coe_nonneg α (quietActivity C P he G hG H ω (concept j)) → i = j := by
  let := G.probability
  obtain ⟨Q,hQ,hQμ,hprice,hlaw⟩ := quietActivity_change C P he G hG H concept
  let := hQ
  exact (race_change_bounds (groundSubfamily G (activitySource concept))
    (quietRate_pos P) he hα H _
    (Measurable.of_eval fun i ↦ quietActivity_measurable C P he G hG H (concept i))
    Q hQμ.2 hprice hlaw).2.2

end
end MindFormal.A699Shared
