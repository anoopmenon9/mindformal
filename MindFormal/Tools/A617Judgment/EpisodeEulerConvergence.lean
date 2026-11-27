import MindFormal.Tools.A617Judgment.EpisodeEulerMeasure
import MindFormal.Tools.A617Judgment.EpisodeMarkedLimit
set_option linter.style.header false

/-! Pathwise convergence and domination of the actual Euler compensated
integrals. The left-limit coefficient determines the limiting jump value. -/
namespace MindFormal.A617Judgment.Episodes.Euler
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open LevyStochCalc.Poisson
open scoped Topology ENNReal
variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  [Fintype M] [MeasurableSingletonClass M]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure M} [IsFiniteMeasure ν]

theorem integral_tendsto (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (ψ : M → Ω → ℝ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) (t : ℝ) (ω : Ω)
    [IsFiniteMeasure ((N.N ω).restrict (past t))]
    (φ : ℝ × M → ℝ)
    (hL : ∀ z : ℝ × M, z.1 ∈ Ioc 0 H →
      Tendsto (ψ z.2 ω) (𝓝[<] z.1) (𝓝 (φ z))) :
    Tendsto (fun n : ℕ ↦ integral N ℱ ψ b hB ha hH (Nat.succ_pos n) t ω) atTop
      (𝓝 ((∫ z, Clock.windowed H φ z ∂(N.N ω).restrict (past t))-
        ∫ z, Clock.windowed H φ z ∂(referenceIntensity ν).restrict (past t))) := by
  have h1 := Clock.integral_markedStep_tendsto_windowed (fun m ↦ ψ m ω) φ
    hH hb (fun m s ↦ hB m ω s) ((N.N ω).restrict (past t)) hL
  have h2 := Clock.integral_markedStep_tendsto_windowed (fun m ↦ ψ m ω) φ
    hH hb (fun m s ↦ hB m ω s) ((referenceIntensity ν).restrict (past t)) hL
  apply (h1.sub h2).congr'
  exact Filter.Eventually.of_forall fun n ↦
    (integral_eq_measure_integrals N ℱ ψ b hB ha hH (Nat.succ_pos n) t ω).symm

theorem integral_bound (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (ψ : M → Ω → ℝ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) (t : ℝ) (ω : Ω)
    [IsFiniteMeasure ((N.N ω).restrict (past t))] :
    |integral N ℱ ψ b hB ha hH hn t ω| ≤
      b*((N.N ω (past t)).toReal+(referenceIntensity ν (past t)).toReal) := by
  rw [integral_eq_measure_integrals N ℱ ψ b hB ha hH hn t ω]
  have hnorm : ∀ z, ‖Clock.markedStep (fun m ↦ ψ m ω) H n z‖ ≤ b := fun z ↦ by
    simpa only [Real.norm_eq_abs] using
      Clock.markedStep_bound (fun m ↦ ψ m ω) hH hn hb (fun m s ↦ hB m ω s) z
  have h1 := norm_integral_le_of_norm_le_const
    (μ := (N.N ω).restrict (past t)) (Filter.Eventually.of_forall hnorm)
  have h2 := norm_integral_le_of_norm_le_const
    (μ := (referenceIntensity ν).restrict (past t)) (Filter.Eventually.of_forall hnorm)
  simp only [Measure.real,Measure.restrict_apply_univ,
    Real.norm_eq_abs] at h1 h2
  exact (abs_sub _ _).trans (by nlinarith [h1,h2])

end
end MindFormal.A617Judgment.Episodes.Euler
