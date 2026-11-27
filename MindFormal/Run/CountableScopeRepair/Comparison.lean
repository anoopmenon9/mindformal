import MindFormal.Run.CountableScopeRepair.Innovation
set_option linter.style.header false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration GroupsWorld
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

/-- Original-source residual energy. The finite coordinate read is combined
first; no independence of state coordinate innovations is asserted. -/
def comparisonBracket (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (f : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 H, ∑' j, ‖(stopSet τ).indicator
    (fun z ↦ (∑ c, a c * E.ownLoading z.2 z.1 c j) - f j z) (t, ω)‖ₑ ^ 2
      ∂MathFin.ItoIntegralL2.timeMeasure

omit [Countable J] in
theorem singleRow_const_coe {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} (H : ℝ≥0) (j : J) (c : ℝ) :
    ∀ᵐ z ∂predMeasure ℱ μ H, ∀ k,
      singleRow H j (constRow (ℱ := ℱ) (μ := μ) H c) k z = if k = j then c else 0 := by
  classical
  filter_upwards [coeFn_constRow (ℱ := ℱ) (μ := μ) H c,
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := predMeasure ℱ μ H))] with z hc hz k
  by_cases hk : k = j
  · subst k
    rw [singleRow_apply_self, hc]
    simp only [ite_true, eq_self]
  · rw [singleRow_apply_ne H j k hk, hz, ite_eq_right hk]
    rfl

end
end MindFormal.CountableScopeRepair
