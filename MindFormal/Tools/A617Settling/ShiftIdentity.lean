import MindFormal.Tools.A617Settling.LikelihoodAlgebra
set_option linter.style.header false

/-! The corrected exponential identity follows from normalization after
a bounded predictable shift. No anticipating stochastic kernel occurs. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem bounded_shift_identity (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (hg : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |g j p| ≤ L) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((itoVec hB T g : Ω → ℝ) ω -
      rowCovPath (finiteRow T f) (finiteRow T g) T ω -
        rowEnergyPath (finiteRow T g) T ω / 2)) ∂boundedTilt hB T f) = 1 := by
  have ha j : ∀ᵐ p ∂predMeasure ℱ μ T, |(f j + g j) p| ≤ K + L := by
    filter_upwards [hf j, hg j, Lp.coeFn_add (f j) (g j)] with p hp hq he
    rw [he, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  have hn := boundedLikelihood_normalized hB T (fun j ↦ f j + g j)
    (K + L) (add_nonneg hK hL) ha
  have hc := ((rowCovPath_adapted (finiteRow T f) (finiteRow T g) T).measurable).mono
    (ℱ.le T) le_rfl
  have hq := ((rowEnergyPath_adapted (finiteRow T g) T).measurable).mono (ℱ.le T) le_rfl
  have hm : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp ((itoVec hB T g : Ω → ℝ) ω -
      rowCovPath (finiteRow T f) (finiteRow T g) T ω -
        rowEnergyPath (finiteRow T g) T ω / 2))) :=
    (((Lp.stronglyMeasurable (itoVec hB T g)).measurable.sub hc).sub
      (hq.div_const 2)).exp.ennreal_ofReal
  rw [boundedTilt, lintegral_withDensity_eq_lintegral_mul μ
    (boundedLikelihood_measurable hB T f).ennreal_ofReal hm]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (boundedLikelihood hB T (fun j ↦ f j + g j) ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [boundedLikelihood_shift hB T f g] with ω hω
      simp only [Pi.mul_apply]
      rw [hω, ENNReal.ofReal_mul
        (show 0 ≤ boundedLikelihood hB T f ω from (Real.exp_pos _).le)]
    _ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hn.1
        (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le), hn.2, ENNReal.ofReal_one]

end
end MindFormal.A617Settling
