import MindFormal.Tools.BrownianFiltration
import BrownianMotion.Gaussian.BrownianMotion

set_option linter.style.header false

/-! The law of a finite Brownian source family.

Finitely many independent standard Brownian sources have one law on their
paths, the product of the standard Wiener law over the sources. It does not
depend on the probability space that carries them, so two experiments on
different grounds with the same finite source set draw their fresh
innovations from the same law. -/

namespace MindFormal.A769RestartConsumers
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The law of finitely many independent standard Brownian paths. -/
def freshSources (J : Type*) [Fintype J] : Measure (J → ℝ≥0 → ℝ) :=
  Measure.pi fun _ : J ↦ gaussianLimit

instance freshSources_probability (J : Type*) [Fintype J] :
    IsProbabilityMeasure (freshSources J) := by
  unfold freshSources
  infer_instance

/-- Every finite family of independent standard Brownian sources has the
law `freshSources`, whatever ground carries it. -/
theorem paths_law {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) :
    μ.map (fun ω j t ↦ B j t ω) = freshSources J := by
  have hf : ∀ j, AEMeasurable (fun ω t ↦ B j t ω) μ := fun j ↦
    (measurable_pi_iff.mpr fun t ↦ hB.measurable j t).aemeasurable
  have h := hB.joint_independent.map_fun_eq_pi_map hf
  refine h.trans ?_
  unfold freshSources
  congr 1
  funext j
  exact ((hB.brownian j).toIsPreBrownianReal.hasLaw_gaussianLimit (hf j)).map_eq

end
end MindFormal.A769RestartConsumers
