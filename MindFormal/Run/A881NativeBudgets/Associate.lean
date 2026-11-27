import MindFormal.Run.A881NativeBudgets.IntervalActivity
import MindFormal.Equations.CompanionAttention.PoolLower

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

/-- Full-pool associate rise, uniformly on every interval of the same native
run. The last implication is the source's declared old-activity/bar test. -/
theorem native_associate_interval (a : A) (i : Fin (N a)) (H : ℝ≥0)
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
          ∀ oldbar : ℝ, oldbar < lower → oldbar < activityPath E a i ω t := by
  classical
  filter_upwards [native_interval_lower E a i H hlo hup]
    with ω hω s t hs hst ht Jlo Splus b hJlo hpool hnoise
  have hb : 0 ≤ b := by
    simpa only [sub_self, abs_zero] using hnoise s ⟨le_rfl, hst⟩
  have htarget (u : ℝ) (hu : u ∈ Icc s t) :
      max (Jlo / (Jlo + Splus) - (E.observed.member a).activity.g) 0 ≤
        targetPath E a i ω u :=
    CompanionAttention.full_pool_lower _ _ _ i (E.observed.member a).activity.σ_pos
      (fun _ ↦ (E.observed.member a).transform.nonneg _) hJlo
      (hpool u hu).1 (hpool u hu).2
  have hh := hω s t hs hst ht _ b hb htarget hnoise
  exact ⟨hh, fun _ hbar ↦ hbar.trans_le hh⟩

end
end MindFormal.A881NativeBudgets
