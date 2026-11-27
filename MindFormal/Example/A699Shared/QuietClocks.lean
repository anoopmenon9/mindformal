import MindFormal.Example.A699Shared.QuietPermutation
import MindFormal.Example.A699Shared.QuietRaceLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried ContentPermutation
open scoped NNReal ENNReal
variable {Ω I : Type*} [MeasurableSpace Ω] {N : ℕ}

def selectedClocks (concept : I → Fin N) (H : ℝ≥0) (α : ℝ)
    (x : C(HorizonTime (H : ℝ), CoholdingExample.State N)) : I → ℝ≥0∞ :=
  fun i ↦ compactFirstHit H.coe_nonneg α (pathCoordinate x (.inr (.inl (concept i))))

theorem selectedClocks_measurable (concept : I → Fin N) (H : ℝ≥0) (α : ℝ) :
    Measurable (selectedClocks concept H α) := by
  apply Measurable.of_eval
  intro i
  apply (compactFirstHit_measurable H.coe_nonneg α).comp
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply
    (show CoordinateIndex (Fin N) 1 Unit Unit from .inr (.inl (concept i)))).comp
    (ContinuousMap.measurable_eval t)

def quietClocks (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (concept : I → Fin N) (H : ℝ≥0) (α : ℝ) (ω : Ω) : I → ℝ≥0∞ :=
  selectedClocks concept H α (stateWindow (C.experiment (by omega) P e he G hG H) 0 H ω)

theorem quietClocks_measurable (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (concept : I → Fin N) (H : ℝ≥0) (α : ℝ) :
    Measurable (quietClocks C P he G hG concept H α) :=
  (selectedClocks_measurable concept H α).comp
    (stateWindow_measurable (C.experiment (by omega) P e he G hG H) 0 H)

/-- The complete joint native first-awareness clocks transport under
content relabeling. A consumer proves its fixed input-map identity and
label map; no distribution or successful read is a hypothesis. -/
theorem quietClocks_permutation (C D : Calendar N) (P : Parameters)
    (p : Fin N ≃ Fin N) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (concept : I → Fin N) (H : ℝ≥0) (α : ℝ)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, D.input t i = C.input t (p i)) :
    IdentDistrib (quietClocks C P he G hG (p ∘ concept) H α)
      (quietClocks D P he G hG concept H α) G.μ G.μ := by
  have h := (native_calendar_permutation C D P p he G hG H hu).comp
    (selectedClocks_measurable concept H α)
  exact h

end
end MindFormal.A699Shared
