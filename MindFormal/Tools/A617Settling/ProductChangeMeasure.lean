import MindFormal.Tools.A617Settling.FiniteChangeMeasure
import MindFormal.Tools.A617Settling.LikelihoodSteps
import MindFormal.Tools.DeterministicBrownianShift.ContinuousPath
set_option linter.style.header false

/-! Projective uniqueness upgrades the corrected finite-dimensional laws
to their full product law without intersecting uncountably many null sets. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem corrected_tests_identDistrib {K : Type*}
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ C)
    (g : K → J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))))
    (hg : ∀ k j, ∀ᵐ p ∂predMeasure ℱ μ T,
      |timeLift (ℱ := ℱ) (μ := μ) T (g k) j p| ≤ L)
    {X Y : K → Ω → ℝ} (hmX : ∀ k, Measurable (X k)) (hmY : ∀ k, Measurable (Y k))
    (heX : ∀ k, X k =ᵐ[boundedTilt hB T f] correctedTest hB T f (timeLift T (g k)))
    (heY : ∀ k, Y k =ᵐ[μ] (DeterministicBrownianShift.Joint.linearIntegral hB T (g k) : Ω → ℝ)) :
    IdentDistrib (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) (boundedTilt hB T f) μ := by
  let := boundedTilt_isProbabilityMeasure hB T f C hC hf
  have hx : AEMeasurable (fun ω k ↦ X k ω) (boundedTilt hB T f) :=
    (Measurable.of_eval hmX).aemeasurable
  have hy : AEMeasurable (fun ω k ↦ Y k ω) μ := (Measurable.of_eval hmY).aemeasurable
  refine ⟨hx, hy, ?_⟩
  have hp := isProjectiveLimit_map hx
  have he (S : Finset K) :
      (boundedTilt hB T f).map (fun ω ↦ S.restrict (fun k ↦ X k ω)) =
        μ.map (fun ω ↦ S.restrict (fun k ↦ Y k ω)) := by
    have hxS : (fun ω ↦ S.restrict (fun k ↦ X k ω)) =ᵐ[boundedTilt hB T f]
        fun ω (k : S) ↦ correctedTest hB T f (timeLift T (g k)) ω := by
      filter_upwards [ae_all_iff.mpr fun k : S ↦ heX k] with ω hω
      exact funext hω
    have hyS : (fun ω ↦ S.restrict (fun k ↦ Y k ω)) =ᵐ[μ]
        fun ω (k : S) ↦ DeterministicBrownianShift.Joint.linearIntegral hB T (g k) ω := by
      filter_upwards [ae_all_iff.mpr fun k : S ↦ heY k] with ω hω
      exact funext hω
    rw [Measure.map_congr hxS, Measure.map_congr hyS]
    exact (finite_corrected_identDistrib hB T f C L hC hL hf
      (fun k : S ↦ g k) (fun k ↦ hg k)).map_eq
  simp_rw [he] at hp
  exact hp.unique (isProjectiveLimit_map hy)

end
end MindFormal.A617Settling
