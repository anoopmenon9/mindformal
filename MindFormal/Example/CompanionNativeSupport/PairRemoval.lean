import MindFormal.Example.CompanionNativeSupport.CorrectedMarginals
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A773ChangeOfMeasure
open AccessibleOutcome A705SupportPrograms
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def RemovalAt (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (ω : Ω)
    (w : CompactSources horizon NoiseRows) : Prop :=
  (((experiment B hB).supportHistory ω).toFinite horizon).coupledHistory =
      ((auxiliarySystem originalNoisySystem).finite horizon w).coupledHistory ∧
    nativeCompactPath ((experiment B hB).supportHistory ω) horizon =
      physicalPathValue ((auxiliarySystem originalNoisySystem).path horizon w)

/-- One equivalent measure and one full corrected source bank identify
both original native solutions with their drift-removal comparisons on
their actual paired good tube. All native histories are derived together. -/
theorem pair_native_removal (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter)
    (hc : c.val ∈ Ioo (-1 : ℝ) 1) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ G.μ ∧ G.μ ≪ Q) ∧
      ∃ W : Ω → SourcePathBank horizon (Bool × Coord),
        Measurable W ∧ IdentDistrib W (sourcePaths (groundBrownian G) horizon) Q G.μ ∧
        ∀ᵐ ω ∂G.μ, PairedGood G hG c ω →
          RemovalAt (coupledGround G identicalParameter)
            (coupledGround_completed G hG identicalParameter) ω
            (coupledNoisyPaths identicalParameter (W ω)) ∧
          RemovalAt (coupledGround G c) (coupledGround_completed G hG c) ω
            (coupledNoisyPaths c (W ω)) := by
  have := G.probability
  obtain ⟨Q,hQ,he,W,hm,hl,hw⟩ := pair_corrected_sources G hG c
  refine ⟨Q,hQ,he,W,hm,hl,?_⟩
  have hz : ∀ᵐ ω ∂G.μ, ∀ j, G.brownian j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (G.isBrownian j).eval_zero_ae_eq_zero
  filter_upwards [hw,hz,
    original_driver_noisy (coupledGround G identicalParameter)
      (coupledGround_completed G hG identicalParameter),
    original_driver_noisy (coupledGround G c) (coupledGround_completed G hG c)]
      with ω hw hz hd0 hd1 hgood
  have hi0 := progressive_real_integrable
    (singleControl_progressive (coupledGround G identicalParameter)
      (coupledGround_completed G hG identicalParameter))
    singleControlBound (singleControl_bound _ _) horizon ω
  have hi1 := progressive_real_integrable
    (singleControl_progressive (coupledGround G c) (coupledGround_completed G hG c))
    singleControlBound (singleControl_bound _ _) horizon ω
  have hip := progressive_real_integrable (pairControl_progressive G hG c)
    (pairControlBound c) (pairControl_bound G hG c) horizon ω
  constructor
  · apply single_native_removal (coupledGround G identicalParameter)
      (coupledGround_completed G hG identicalParameter) ω hgood.1
      (fun t ht d ↦ (hgood.2.2 t ht d).1) ?_ hd0 _
      (corrected_first_marginal G hG c W ω hw) hi0
    intro j
    rw [identical_sources,hz]
  · apply single_native_removal (coupledGround G c) (coupledGround_completed G hG c)
      ω hgood.2.1 (fun t ht d ↦ (hgood.2.2 t ht d).2) ?_ hd1 _
      (corrected_coupled_marginal G hG c (couplingSine_pos c hc).ne' W ω hw hip) hi1
    intro j
    rw [coupledGround_sources,hz,hz]
    ring

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
