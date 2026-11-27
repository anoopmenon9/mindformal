import MindFormal.Tools.A617Judgment.EpisodeMarkedStep
set_option linter.style.header false

/-! Dominated convergence of bounded left-grid marked integrands on an
actual finite measure supported in the clock window. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
variable {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]

theorem integral_markedStep_tendsto (ψ : M → ℝ → ℝ) (φ : ℝ × M → ℝ)
    {H b : ℝ} (hH : 0 < H) (hb : 0 ≤ b) (hψ : ∀ m t, |ψ m t| ≤ b)
    (μ : Measure (ℝ × M)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, z.1 ∈ Ioc 0 H)
    (hL : ∀ᵐ z ∂μ, Tendsto (ψ z.2) (𝓝[<] z.1) (𝓝 (φ z))) :
    Tendsto (fun n : ℕ ↦ ∫ z, markedStep ψ H (n+1) z ∂μ) atTop
      (𝓝 (∫ z, φ z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ b)
    (fun n ↦ (markedStep_measurable ψ H (n+1)).aestronglyMeasurable) (integrable_const b)
  · intro n
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using markedStep_bound ψ hH (Nat.succ_pos n) hb hψ z
  · filter_upwards [hμ,hL] with z hz hlim
    have hh := hlim.comp (leftSample_tendsto_left hz)
    apply hh.congr'
    exact Filter.Eventually.of_forall fun n ↦ by
      change ψ z.2 (leftSample H (n+1) z.1) = markedStep ψ H (n+1) z
      rw [markedStep_eq_timeStep,timeStep_eq_sample _ hH (Nat.succ_pos n) hz]

def windowed (H : ℝ) (φ : ℝ × M → ℝ) : ℝ × M → ℝ :=
  (Ioc 0 H ×ˢ univ).indicator φ

omit [MeasurableSpace M] [MeasurableSingletonClass M] in
theorem markedStep_tendsto_windowed (ψ : M → ℝ → ℝ) (φ : ℝ × M → ℝ)
    {H : ℝ} (hH : 0 < H)
    (hL : ∀ z : ℝ × M, z.1 ∈ Ioc 0 H →
      Tendsto (ψ z.2) (𝓝[<] z.1) (𝓝 (φ z))) (z : ℝ × M) :
    Tendsto (fun n : ℕ ↦ markedStep ψ H (n+1) z) atTop (𝓝 (windowed H φ z)) := by
  by_cases hz : z.1 ∈ Ioc 0 H
  · rw [windowed,Set.indicator_of_mem (Set.mk_mem_prod hz (Set.mem_univ _))]
    have hh := (hL z hz).comp (leftSample_tendsto_left hz)
    apply hh.congr'
    exact Filter.Eventually.of_forall fun n ↦ by
      change ψ z.2 (leftSample H (n+1) z.1) = markedStep ψ H (n+1) z
      rw [markedStep_eq_timeStep,timeStep_eq_sample _ hH (Nat.succ_pos n) hz]
  · have hz' : z ∉ Ioc 0 H ×ˢ (univ : Set M) := fun h ↦ hz h.1
    rw [windowed,Set.indicator_of_notMem hz']
    apply tendsto_const_nhds.congr'
    exact Filter.Eventually.of_forall fun n ↦ by
      change 0 = markedStep ψ H (n+1) z
      rw [markedStep_eq_timeStep,timeStep_eq_zero _ hH (Nat.succ_pos n) hz]

theorem integral_markedStep_tendsto_windowed (ψ : M → ℝ → ℝ) (φ : ℝ × M → ℝ)
    {H b : ℝ} (hH : 0 < H) (hb : 0 ≤ b) (hψ : ∀ m t, |ψ m t| ≤ b)
    (μ : Measure (ℝ × M)) [IsFiniteMeasure μ]
    (hL : ∀ z : ℝ × M, z.1 ∈ Ioc 0 H →
      Tendsto (ψ z.2) (𝓝[<] z.1) (𝓝 (φ z))) :
    Tendsto (fun n : ℕ ↦ ∫ z, markedStep ψ H (n+1) z ∂μ) atTop
      (𝓝 (∫ z, windowed H φ z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ b)
    (fun n ↦ (markedStep_measurable ψ H (n+1)).aestronglyMeasurable) (integrable_const b)
  · intro n
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using markedStep_bound ψ hH (Nat.succ_pos n) hb hψ z
  · exact Filter.Eventually.of_forall (markedStep_tendsto_windowed ψ φ hH hL)

end
end MindFormal.A617Judgment.Episodes.Clock
