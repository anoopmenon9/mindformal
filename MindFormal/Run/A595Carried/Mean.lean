import MindFormal.Run.Ground
import MindFormal.Tools.BrownianFiltration
import Mathlib.Probability.ConditionalExpectation

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The original ground, rather than an independent substitute driver,
gives zero conditional drift to every constant innovation row. -/
theorem original_increment_conditional_mean {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    (G : EquationGround Ω J) (j : J) (ε : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    G.μ[fun ω ↦ ε * (G.brownian j t ω - G.brownian j s ω) | G.filtration s]
      =ᵐ[G.μ] 0 := by
  let := G.probability
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  let f : Ω → ℝ := fun ω ↦ ε * (G.brownian j t ω - G.brownian j s ω)
  have hf : Measurable f := ((hB.measurable j t).sub (hB.measurable j s)).const_mul ε
  have hi : Indep (G.filtration s) (MeasurableSpace.comap f inferInstance) G.μ := by
    apply indep_of_indep_of_le_right (G.future_independent s)
    have hh : Measurable (fun z : J × ℝ≥0 → ℝ ↦ ε * z (j, t - s)) :=
      by fun_prop
    have he : f = (fun z : J × ℝ≥0 → ℝ ↦ ε * z (j, t - s)) ∘
        (fun ω p ↦ G.brownian p.1 (s + p.2) ω - G.brownian p.1 s ω) := by
      funext ω
      simp [f, add_tsub_cancel_of_le hst]
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hh.comap_le
  have hc := condExp_indep_eq hf.comap_le (G.filtration.le s)
    (show StronglyMeasurable[MeasurableSpace.comap f inferInstance] f from
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable) hi.symm
  have hz : ∫ ω, f ω ∂G.μ = 0 := by
    dsimp only [f]
    rw [integral_const_mul, hB.integral_increment, mul_zero]
  change G.μ[f | G.filtration s] =ᵐ[G.μ] 0
  filter_upwards [hc] with ω hω
  change _ = 0
  simpa only [hz] using hω

end
end MindFormal.A595Carried
