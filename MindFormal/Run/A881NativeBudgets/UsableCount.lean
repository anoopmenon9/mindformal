import MindFormal.Run.A881NativeBudgets.RoundMaintenance
import MindFormal.Tools.A881NativeBudgets.Counts

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def trackingError (ν e₀ dT b t : ℝ) : ℝ :=
  e₀ * Real.exp (-ν * t) + dT * (1 - Real.exp (-ν * t)) + 4 * b

/-- The simultaneous full usable-count bracket for arbitrary integrable
switching comparison paths on the original complete experiment. -/
theorem native_usable_count_brackets (a : A) (H : ℝ≥0)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ (memory : Finset (Fin (N a))) (R : Fin (N a) → ℝ → ℝ)
      (xₑ e₀ dT b : Fin (N a) → ℝ) (D required : ℝ),
      0 ≤ D → D ≤ H →
      (∀ i, IntervalIntegrable (R i) volume 0 H) → (∀ i, 0 ≤ b i) →
      (∀ i, |activityPath E a i ω 0 - xₑ i| ≤ e₀ i) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) D, |targetPath E a i ω u - R i u| ≤ dT i) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) D,
        |innovationPath E a i ω u - innovationPath E a i ω 0| ≤ b i) →
      let y := fun i ↦ expConv (E.observed.member a).activity.ν (xₑ i) (R i) D
      let error := fun i ↦ trackingError (E.observed.member a).activity.ν (e₀ i) (dT i) (b i) D
      (∀ i, |activityPath E a i ω D - y i| ≤ error i) ∧
        (memory.filter fun i ↦ required + error i ≤ y i).card ≤
          usableCount memory (fun i ↦ activityPath E a i ω D) required ∧
        usableCount memory (fun i ↦ activityPath E a i ω D) required ≤
          (memory.filter fun i ↦ required - error i ≤ y i).card := by
  filter_upwards [ae_all_iff.mpr fun i ↦ native_interval_tracking E a i H (hlo i) (hup i)]
    with ω hω memory R xₑ e₀ dT b D required hD hH hR hb he ht hw
  have hh (i : Fin (N a)) : |activityPath E a i ω D -
      expConv (E.observed.member a).activity.ν (xₑ i) (R i) D| ≤
      trackingError (E.observed.member a).activity.ν (e₀ i) (dT i) (b i) D := by
    have h := hω i 0 D le_rfl hD hH (R i) (xₑ i) (e₀ i) (dT i) (b i)
      (hR i) (hb i) (he i) (ht i) (hw i)
    simpa only [zero_add, sub_zero, trackingError] using h
  exact ⟨hh, usable_count_brackets memory _ _ _ required (fun i _ ↦ hh i)⟩

end
end MindFormal.A881NativeBudgets
