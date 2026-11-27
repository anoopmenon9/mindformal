import MindFormal.Run.A881NativeBudgets.IntervalActivity
import MindFormal.Run.CompanionAttention.NativeClock
import MindFormal.Tools.A881NativeBudgets.Visits
import MindFormal.Tools.A881NativeBudgets.RoundMap

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds CompanionAttention
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The source permits selected returns as premises for this conditional
calculation. Their times are literal native IV events, so nonnegative cuts
and the refractory price follow from the original clock itself. -/
theorem native_visits_error {K : Type*} [Fintype K]
    (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ (cut height : K → ℝ) (D xₑ e₀ dT b : ℝ),
      0 ≤ D → D ≤ H → 0 ≤ b →
      (∀ k, ∃ q, ((nativeClock E a H ω true).search q).event = some (cut k, i)) →
      |activityPath E a i ω 0 - xₑ| ≤ e₀ →
      (∀ u ∈ Icc (0 : ℝ) D,
        |targetPath E a i ω u - visitsTarget cut height ((E.observed.member a).pause true) u| ≤ dT) →
      (∀ u ∈ Icc (0 : ℝ) D,
        |innovationPath E a i ω u - innovationPath E a i ω 0| ≤ b) →
      let comparison := xₑ * Real.exp (-(E.observed.member a).activity.ν * D) +
        ∑ k, if cut k < D then height k *
          (Real.exp (-(E.observed.member a).activity.ν *
              (D - min D (cut k + (E.observed.member a).pause true))) -
            Real.exp (-(E.observed.member a).activity.ν * (D - cut k))) else 0
      let error := e₀ * Real.exp (-(E.observed.member a).activity.ν * D) +
        dT * (1 - Real.exp (-(E.observed.member a).activity.ν * D)) + 4 * b
      |activityPath E a i ω D - comparison| ≤ error ∧
        (∀ threshold, threshold + error ≤ comparison → threshold ≤ activityPath E a i ω D) ∧
        (∀ threshold, comparison + error < threshold → activityPath E a i ω D < threshold) := by
  filter_upwards [native_interval_tracking E a i H hlo hup]
    with ω hω cut height D xₑ e₀ dT b hD ht hb hreturns he htarget hnoise
  have hc (k : K) : 0 ≤ cut k := by
    obtain ⟨q, hq⟩ := hreturns k
    exact (mul_nonneg (Nat.cast_nonneg q) (E.observed.pause_positive a true).le).trans
      (native_event_time_lower (nativeClock E a H ω true) q (cut k) i hq)
  have hh := hω 0 D le_rfl hD ht
    (visitsTarget cut height ((E.observed.member a).pause true)) xₑ e₀ dT b
    (visitsTarget_integrable _ _ _ _ _) hb he htarget hnoise
  simp only [zero_add, sub_zero] at hh
  rw [expConv_visits (E.observed.member a).activity.ν_pos
    (E.observed.pause_positive a true).le hD cut height hc xₑ] at hh
  exact ⟨hh, fun _ ha ↦ by linarith [(abs_le.mp hh).1],
    fun _ ha ↦ by linarith [(abs_le.mp hh).2]⟩

end
end MindFormal.A881NativeBudgets
