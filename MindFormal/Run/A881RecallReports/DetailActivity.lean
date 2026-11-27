import MindFormal.Tools.A881RecallReports.Detail
import MindFormal.Run.A881RecallReports.Confidence

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def detailError (a : A) (h eb dT b : ℝ) : ℝ :=
  Real.exp (-(E.observed.member a).activity.ν * h) * eb +
    2 * dT * (1 - Real.exp (-(E.observed.member a).activity.ν * h)) + 8 * b

/-- The sharp 22.4 error from the original two innovations on a later
interval. All test-time writing, focus and full-pool changes enter dT. -/
theorem native_detail_difference (a : A) (e d : Fin (N a)) (H : ℝ≥0)
    (helo : (E.normal.range a).lower (.inr (.inl e)) = some 0)
    (heup : (E.normal.range a).upper (.inr (.inl e)) = none)
    (hdlo : (E.normal.range a).lower (.inr (.inl d)) = some 0)
    (hdup : (E.normal.range a).upper (.inr (.inl d)) = none) :
    ∀ᵐ ω ∂μ, ∀ s h θe θd eb dT b : ℝ,
      0 ≤ s → 0 ≤ h → s + h ≤ H → 0 ≤ b →
      |activityPath E a e ω s - activityPath E a d ω s| ≤ eb →
      (∀ t ∈ Icc s (s + h), |targetPath E a e ω t - θe| ≤ dT) →
      (∀ t ∈ Icc s (s + h), |targetPath E a d ω t - θd| ≤ dT) →
      (∀ t ∈ Icc s (s + h), |innovationPath E a e ω t - innovationPath E a e ω s| ≤ b) →
      (∀ t ∈ Icc s (s + h), |innovationPath E a d ω t - innovationPath E a d ω s| ≤ b) →
      |(activityPath E a e ω (s + h) - activityPath E a d ω (s + h)) -
        (1 - Real.exp (-(E.observed.member a).activity.ν * h)) * (θe - θd)| ≤
          detailError E a h eb dT b := by
  filter_upwards [A881NativeBudgets.native_interval_tracking E a e H helo heup,
    A881NativeBudgets.native_interval_tracking E a d H hdlo hdup]
    with ω he hd s h θe θd eb dT b hs hh hH hb hstart hTe hTd hne hnd
  have he' := he s (s + h) hs (by linarith) hH (fun _ ↦ θe)
    (activityPath E a e ω s) 0 dT b intervalIntegrable_const hb (by simp) hTe hne
  have hd' := hd s (s + h) hs (by linarith) hH (fun _ ↦ θd)
    (activityPath E a d ω s) 0 dT b intervalIntegrable_const hb (by simp) hTd hnd
  simp only [add_sub_cancel_left, zero_mul, zero_add,
    A640SharedReports.expConv_constant (E.observed.member a).activity.ν_pos] at he' hd'
  have hdiff := detail_difference_error
    (Real.exp_pos (-(E.observed.member a).activity.ν * h)).le hstart he' hd'
  dsimp only [detailError]
  nlinarith [abs_nonneg ((activityPath E a e ω (s + h) - activityPath E a d ω (s + h)) -
    (1 - Real.exp (-(E.observed.member a).activity.ν * h)) * (θe - θd))]

end
end MindFormal.A881RecallReports
