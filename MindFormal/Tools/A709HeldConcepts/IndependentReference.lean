import MindFormal.Tools.A709HeldConcepts.JointLaw
import MindFormal.Tools.A699Shared.HeldRaceAtoms
import MindFormal.Tools.A699Shared.HeldBias
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory
open A699Shared
open DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def copyProcess (W : ℝ≥0 → Ω → ℝ) : I → ℝ≥0 → (I → Ω) → ℝ :=
  fun i t ω ↦ W t (ω i)

omit [Fintype I] in
theorem copy_measurable (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (i : I) (t : ℝ≥0) : Measurable (copyProcess (I := I) W i t) :=
  (hm t).comp (measurable_pi_apply i)

/-- An auxiliary product realization, used only to apply installed G09.
Its law is transported back to the actual compact native innovations. -/
theorem copyBrownian {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ)
    (hm : ∀ t, Measurable (W t)) :
    BrownianFiltration (Measure.pi (fun _ : I ↦ μ))
      (jointNatural (copyProcess W) (copy_measurable W hm)) (copyProcess W) :=
  joint_natural
    (fun i ↦ BrownianTube.brownian_comp_measurePreserving hW
      (measurePreserving_eval (fun _ : I ↦ μ) i))
    (copy_measurable W hm)
    (iIndepFun_pi (fun _ ↦ (Measurable.of_eval hm).aemeasurable))

/-- Independence is required only of the ACTUAL innovations restricted
to [0,H]. Their proof extensions need not be jointly independent. -/
theorem independent_compact_law {W : I → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsBrownianReal (W i) μ) (hm : ∀ i t, Measurable (W i t))
    (hc : ∀ i ω, Continuous (fun t ↦ W i t ω)) (H : ℝ≥0)
    (hi : iIndepFun (fun i ↦ BrownianTube.horizonPath (W i) (hc i) H) μ)
    {U : ℝ≥0 → Ω → ℝ} (hU : IsBrownianReal U μ) (hmU : ∀ t, Measurable (U t)) :
    IdentDistrib (fun ω i ↦ BrownianTube.horizonPath (W i) (hc i) H ω)
      (sourcePaths (copyBrownian (I := I) hU hmU) H) μ (Measure.pi (fun _ : I ↦ μ)) := by
  let hR := copyBrownian (I := I) hU hmU
  have hx i := BrownianTube.measurable_horizonPath (hm i) (hc i) H
  have hy i := (measurable_pi_apply i).comp (sourcePaths_measurable hR H)
  have he (i : I) : μ.map (BrownianTube.horizonPath (W i) (hc i) H) =
      (Measure.pi (fun _ : I ↦ μ)).map (fun ω ↦ sourcePaths hR H ω i) := by
    apply BrownianTube.map_horizonPath_eq (hm i) (continuousSource_measurable hR i)
      (hc i) (continuousSource_continuous hR i)
    exact ((hW i).toIsPreBrownianReal.hasLaw_gaussianLimit
      (Measurable.of_eval (hm i)).aemeasurable).map_eq.trans
      ((continuousSource_brownian hR i).toIsPreBrownianReal.hasLaw_gaussianLimit
        (Measurable.of_eval (continuousSource_measurable hR i)).aemeasurable).map_eq.symm
  refine ⟨(Measurable.of_eval hx).aemeasurable, (sourcePaths_measurable hR H).aemeasurable, ?_⟩
  exact (hi.map_fun_eq_pi_map (fun i ↦ (hx i).aemeasurable)).trans
    ((congrArg Measure.pi (funext he)).trans
      ((A617Settling.sourcePaths_independent hR H).map_fun_eq_pi_map
        (fun i ↦ (hy i).aemeasurable)).symm)

end
end MindFormal.A709HeldConcepts
