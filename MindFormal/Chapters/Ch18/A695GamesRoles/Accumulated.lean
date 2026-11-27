import MindTag
import MindFormal.Run.A695GamesRoles.Accumulated

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Exact accumulated native margin, for every carrier in one original
world. The continuous original innovation and minimal floor are included
in the variation-of-constants formula; no innovation mean is discarded. -/
@[clause "23.7" 34]
theorem result_23_7_34_L697 (a : A) (H : ℝ≥0)
    (floor : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (uncapped : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ i : Fin (N a),
      ∃ x w k : C(HorizonTime H, ℝ),
        (∀ t, x t = mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) i) ∧
        (∀ t, w t = CountableScopeRepair.CompleteProjection.coordinateInnovation E a
          (.inr (.inl i)) ⟨t, t.property.1⟩ ω) ∧
        k ⟨0, le_rfl, H.coe_nonneg⟩ = 0 ∧ Monotone k ∧
        (∀ b c, b ≤ c → (∀ t ∈ Icc b c, 0 < x t) → k b = k c) ∧
        ∀ t : HorizonTime H, ∀ bar : ℝ,
          let accumulated :=
            expConv (E.observed.member a).activity.ν (x ⟨0, le_rfl, H.coe_nonneg⟩)
              (fun s ↦ GivenCompleteHistory.target E.observed a s.toNNReal ω i -
                (w.IccExtend H.coe_nonneg s + k.IccExtend H.coe_nonneg s)) t +
              w t + k t - bar
          mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) i - bar = accumulated ∧
            (bar ≤ mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) i ↔
              0 ≤ accumulated) := by
  exact native_accumulated E a H floor uncapped

end
end MindFormal.A695GamesRoles
