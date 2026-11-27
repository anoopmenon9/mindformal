import MindFormal.Tools.A617Settling.BoundedLikelihood
import MindFormal.Tools.GroupsWorld.CovarianceDensity
set_option linter.style.header false

/-! Equivalent bounded-drift likelihoods and their joint shift identity.
Polarization uses the actual predictable cross-energy, including dependence
of every loading on the whole original filtration. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Fintype J] [IsProbabilityMeasure μ] in
theorem finiteRow_add [Finite J] (T : ℝ≥0) (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    finiteRow T (fun j ↦ f j + g j) = finiteRow T f + finiteRow T g := by
  apply Subtype.ext
  rfl

theorem itoVec_add (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVec hB T (fun j ↦ f j + g j) = itoVec hB T f + itoVec hB T g := by
  simp only [itoVec, map_add, Finset.sum_add_distrib]

theorem boundedLikelihood_shift (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    boundedLikelihood hB T (fun j ↦ f j + g j) =ᵐ[μ] fun ω ↦
      boundedLikelihood hB T f ω * Real.exp ((itoVec hB T g : Ω → ℝ) ω -
        rowCovPath (finiteRow T f) (finiteRow T g) T ω -
          rowEnergyPath (finiteRow T g) T ω / 2) := by
  have hi := Lp.coeFn_add (itoVec hB T f) (itoVec hB T g)
  have hc := rowCovPath_polarization (finiteRow T f) (finiteRow T g)
  filter_upwards [hi, hc] with ω hω hh
  have hp := hh T
  simp only [boundedLikelihood, itoVec_add, finiteRow_add, hω, Pi.add_apply]
  rw [← Real.exp_add]
  congr 1
  linarith

theorem boundedLikelihood_measurable (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) : Measurable (boundedLikelihood hB T f) := by
  have hq := ((rowEnergyPath_adapted (finiteRow T f) T).measurable).mono (ℱ.le T) le_rfl
  exact ((Lp.stronglyMeasurable (itoVec hB T f)).measurable.sub (hq.div_const 2)).exp

def boundedTilt (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (boundedLikelihood hB T f ω))

theorem boundedTilt_equivalent (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    boundedTilt hB T f ≪ μ ∧ μ ≪ boundedTilt hB T f := by
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact (boundedLikelihood_measurable hB T f).ennreal_ofReal.aemeasurable
  · exact Eventually.of_forall fun ω ↦
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem boundedTilt_isProbabilityMeasure (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) :
    IsProbabilityMeasure (boundedTilt hB T f) := by
  have h := boundedLikelihood_normalized hB T f K hK hf
  constructor
  rw [boundedTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.1
      (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le), h.2]
  exact ENNReal.ofReal_one

end
end MindFormal.A617Settling
