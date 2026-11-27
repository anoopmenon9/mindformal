import MindFormal.Run.A695LogicPaper.WeightedTail
import MindFormal.Run.CountableContinuationRepair.Rows

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows CountableContinuationRepair A630NativeMargins
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def activityOriginalWindow (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ) :
    Window hB H (CompleteProjection.coordinateInnovation E a (.inr (.inl i)))
      (fun z j ↦ (E.observed.member a).amplitude
        (E.observed.path a z.1 z.2, E.observed.input z.1 z.2 a,
          E.observed.rawMode z.1 z.2 a) (.inr (.inl i)) j) := by
  classical
  let w := CompleteProjection.window E a (coordinateWeight (.inr (.inl i))) H k
  exact {
    time := w.time
    time_le := w.time_le
    stopping := w.stopping
    row := w.row
    row_native := by
      filter_upwards [w.row_native] with ω hn
      filter_upwards [hn] with t ht j
      simpa only [coordinate_loading] using ht j
    path_native := by
      filter_upwards [w.path_native] with ω hn
      simpa only [coordinate_innovation] using hn }

theorem complete_weighted_tail (a : A) (i : Fin (N a)) (H : ℝ≥0)
    {G b : ℝ} (hb : 0 < b)
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H,
      ∑ j, ((E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
          (.inr (.inl i)) j) ^ 2 ≤ G ^ 2) :
    μ.real {ω | ∃ t ≤ H, b ≤ |discountedPrimitive (E.observed.member a).activity.ν H
      (CompleteProjection.coordinateInnovation E a (.inr (.inl i))) t ω|} ≤
      rowPrice b (G ^ 2*((1-Real.exp (-2*(E.observed.member a).activity.ν*H))/
        (2*(E.observed.member a).activity.ν))) := by
  classical
  apply weighted_native_tail (activityOriginalWindow E a i H) _
    (E.observed.member a).activity.ν_pos hb bound
  exact CompleteProjection.window_covers E a (coordinateWeight (.inr (.inl i))) H

/-- A coefficient certificate bounds the complete actual original row.
Physicality is needed only almost surely; null paths impose no new bound. -/
theorem complete_activity_loading_bound (a : A) (i : Fin (N a)) (H : ℝ≥0)
    {G : ℝ} (hG : ∀ z ∈ instanceArgumentDomain,
      ∑ j, ((E.observed.member a).amplitude z (.inr (.inl i)) j) ^ 2 ≤ G ^ 2) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H,
      ∑ j, ((E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
          (.inr (.inl i)) j) ^ 2 ≤ G ^ 2 := by
  filter_upwards [E.observed.physical] with ω hp t _
  apply hG
  exact ⟨hp a t, E.observed.input_nonnegative t ω a,
    E.observed.rawMode_binary t ω a⟩

end
end MindFormal.A695LogicPaper
