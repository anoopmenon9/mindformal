import MindFormal.Tools.A617Judgment.EpisodeActualIntegrals
import MindFormal.Tools.A617Judgment.EpisodeCumulativeRight
set_option linter.style.header false

/-! The explicitly compensated martingale is the pathwise polynomial
Dynkin process on the complete certified horizon. Its cumulative
integrals also give right-continuity at every real time. -/
namespace MindFormal.A617Judgment.Episodes.Clock.Corrector
noncomputable section
open MeasureTheory Filter Set
open LevyStochCalc.Poisson
open scoped Topology NNReal ENNReal
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I]

omit [DecidableEq I] in
theorem actual_rightContinuous (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (ω : Space (I → I)) :
    IsRightContinuous (fun t ↦ c.actual q ρ t ω) := by
  classical
  by_cases hω : Simple ω
  · simp only [actual,ite_eq_left hω]
    apply IsRightContinuous.sub
    · apply Euler.cumulative_right
      intro T
      let : IsFiniteMeasure ((superposition ω).restrict (Euler.past T)) := finite_window ω hω.1 T
      exact c.leftIntegrand_integrable ω _
    · exact Euler.cumulative_right fun T ↦ c.leftIntegrand_integrable ω _
  · simpa only [actual,ite_eq_right hω] using
      (continuous_const.isRightContinuous : IsRightContinuous (fun _ : ℝ ↦ (0 : ℝ)))

theorem actual_eq_dynkin (c : Corrector I) (G : Generator I) (q : ℝ≥0)
    (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i)
    (ω : Space (I → I)) (hω : Simple ω) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ c.H) :
    c.actual q (G.markLaw q hq hcap) t ω =
      Quadratic.dynkin c.p G c.ν c.rate c.A (world ω c.K c.initial) c.initial t := by
  rw [actual,ite_eq_left hω,c.random_integral_native ω hω htH,
    c.reference_integral_native q (G.markLaw q hq hcap) ω hω ht0 htH]
  exact (Quadratic.clock_compensation G q hq hcap c.p c.ν c.rate c.A ω hω c.K
    c.initial ht0).symm

end
end MindFormal.A617Judgment.Episodes.Clock.Corrector
