import MindFormal.Run.A630NativeMargins.WeightedInnovation
import MindFormal.Run.A630NativeMargins.InnovationMaximal
import MindFormal.Run.CalibrationTransfer.Coordinates

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def activityInnovation (a : A) (i : Fin (N a)) : ℝ≥0 → Ω → ℝ :=
  CompleteProjection.coordinateInnovation E a (.inr (.inl i))

def activityLoading (a : A) (i : Fin (N a)) (z : ℝ≥0 × Ω) (j : J) : ℝ :=
  (E.observed.member a).amplitude
    (E.observed.path a z.1 z.2, E.observed.input z.1 z.2 a,
      E.observed.rawMode z.1 z.2 a) (.inr (.inl i)) j

/-- These are the supplied complete run's original activity windows,
with their derived localization coverage; no martingale-limit assumption
or conditional no-floor event is inserted. -/
def activityWindow (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ) :
    OriginalWindows.Window hB H (activityInnovation E a i) (activityLoading E a i) := by
  let w := CompleteProjection.window E a (coordinateWeight (.inr (.inl i))) H k
  exact { w with
    row_native := by simpa only [coordinate_loading, activityLoading] using w.row_native
    path_native := by simpa only [coordinate_innovation, activityInnovation] using w.path_native }

theorem activityWindow_covers (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ k, (activityWindow E a i H k).time ω = H := by
  simpa only [activityWindow] using
    CompleteProjection.window_covers E a (coordinateWeight (.inr (.inl i))) H

/-- A652: finite global activity loading and the deterministic kernel
give a truly centered, integrable actual stochastic convolution. -/
theorem activity_damped_mean_zero (a : A) (i : Fin (N a)) (H : ℝ≥0) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (dampedInnovation (E.observed.member a).activity.ν H
      (activityInnovation E a i)) μ ∧
      (∫ ω, dampedInnovation (E.observed.member a).activity.ν H
        (activityInnovation E a i) ω ∂μ) = 0 :=
  bounded_damped_innovation_mean (activityWindow E a i H)
    (activityWindow_covers E a i H) (E.observed.member a).activity.ν_pos bound

theorem activity_innovation_mean_zero (a : A) (i : Fin (N a)) (H : ℝ≥0) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (activityInnovation E a i H) μ ∧
      (∫ ω, activityInnovation E a i H ω ∂μ) = 0 :=
  (bounded_innovation_mean (activityWindow E a i H)
    (activityWindow_covers E a i H) bound).imp_right And.left

theorem activity_excursion_memLp (a : A) (i : Fin (N a)) (H : ℝ≥0) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    MemLp (innovationSup H (activityInnovation E a i)) 2 μ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ H,
        |activityInnovation E a i t ω| ≤ innovationSup H (activityInnovation E a i) ω :=
  bounded_innovation_sup_memLp (activityWindow E a i H)
    (activityWindow_covers E a i H) bound

end
end MindFormal.A630NativeMargins
