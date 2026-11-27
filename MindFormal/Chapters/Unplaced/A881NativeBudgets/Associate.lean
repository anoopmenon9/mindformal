import MindTag
import MindFormal.Run.A881NativeBudgets.Associate

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 04.17.4, ORDER L883. For every admitted complete native experiment with
its actual zero-only activity floor and every finite original horizon H,
almost every path obeys the bound on EVERY 0 ≤ s ≤ t ≤ H of that SAME run.
Jlo > 0 bounds the full transmitted receiver input, including every signed
relation, drive and residue; Splus bounds sigma plus ALL other transformed
inputs throughout [s,t]. The original activity innovation increments from s
have budget b. Activity at t is at least its damped actual entering activity
plus max(Jlo/(Jlo+Splus)-g,0) times the relaxation factor, minus 4b.
If this expression exceeds the declared old activity/bar, the associate
strictly exceeds that bar. These are precisely the printed complete-pool,
duration and noise conditions (A); the sign of a link alone supplies none
of them. All native clocks, world and writers remain live. No restart
experiment, supplied time-shift identification or proof step is assumed. -/
@[clause "04.17" 4]
theorem result_04_17_4_L883 (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
      ∀ Jlo Splus b : ℝ, 0 < Jlo →
        (∀ u ∈ Icc s t,
          Jlo ≤ GivenCompleteHistory.support E.observed a u.toNNReal ω i ∧
          (E.observed.member a).activity.σ +
            ∑ j ∈ Finset.univ.erase i,
              GivenCompleteHistory.support E.observed a u.toNNReal ω j ≤ Splus) →
        (∀ u ∈ Icc s t,
          |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
        let lower := Real.exp (-(E.observed.member a).activity.ν * (t - s)) *
            activityPath E a i ω s +
          max (Jlo / (Jlo + Splus) - (E.observed.member a).activity.g) 0 *
            (1 - Real.exp (-(E.observed.member a).activity.ν * (t - s))) - 4 * b
        lower ≤ activityPath E a i ω t ∧
          ∀ oldbar : ℝ, oldbar < lower → oldbar < activityPath E a i ω t :=
  native_associate_interval E a i H hlo hup

end
end MindFormal.A881NativeBudgets
