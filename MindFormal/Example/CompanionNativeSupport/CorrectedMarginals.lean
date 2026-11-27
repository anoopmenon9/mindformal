import MindFormal.Example.CompanionNativeSupport.ReleaseTrade
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A773ChangeOfMeasure
open AccessibleOutcome A705SupportPrograms
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def coupledNoisyPaths (c : CouplingParameter) (w : SourcePathBank horizon (Bool × Coord)) :
    CompactSources horizon NoiseRows := fun j ↦
  c.val • w (true,noisyIndex j) + couplingSine c • w (false,noisyIndex j)

theorem coupledNoisyPaths_continuous (c : CouplingParameter) :
    Continuous (coupledNoisyPaths c) := by
  apply continuous_pi
  intro j
  unfold coupledNoisyPaths
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω]

theorem corrected_first_marginal (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter)
    (W : Ω → SourcePathBank horizon (Bool × Coord)) (ω : Ω)
    (hw : ∀ j t, W ω j t = G.brownian j t ω -
      ∫ s in Ioc 0 (t : ℝ≥0), pairControl G hG c s ω j ∂timeMeasure)
    (j : NoiseRows) (t : Icc (0 : ℝ≥0) horizon) :
    coupledNoisyPaths identicalParameter (W ω) j t =
      (coupledGround G identicalParameter).brownian (noisyIndex j) t ω -
        ∫ s in Ioc 0 (t : ℝ≥0), -singleControl (coupledGround G identicalParameter)
          (coupledGround_completed G hG identicalParameter) s ω j ∂timeMeasure := by
  simp only [coupledNoisyPaths,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  have hv : identicalParameter.val = 1 := rfl
  have hs : couplingSine identicalParameter = 0 := by simp [couplingSine,hv]
  simp only [hv,hs,one_mul,zero_mul,add_zero]
  rw [hw,identical_sources]
  simp_rw [pairControl_first]

theorem corrected_coupled_marginal (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) (hc : couplingSine c ≠ 0)
    (W : Ω → SourcePathBank horizon (Bool × Coord)) (ω : Ω)
    (hw : ∀ j t, W ω j t = G.brownian j t ω -
      ∫ s in Ioc 0 (t : ℝ≥0), pairControl G hG c s ω j ∂timeMeasure)
    (hi : IntervalIntegrable (fun s : ℝ ↦ pairControl G hG c s.toNNReal ω)
      volume 0 (horizon : ℝ)) (j : NoiseRows) (t : Icc (0 : ℝ≥0) horizon) :
    coupledNoisyPaths c (W ω) j t =
      (coupledGround G c).brownian (noisyIndex j) t ω -
        ∫ s in Ioc 0 (t : ℝ≥0), -singleControl (coupledGround G c)
          (coupledGround_completed G hG c) s ω j ∂timeMeasure := by
  have hsub : uIcc (0 : ℝ) (t : ℝ≥0) ⊆ uIcc (0 : ℝ) horizon := by
    rw [uIcc_of_le (t : ℝ≥0).coe_nonneg,uIcc_of_le horizon.coe_nonneg]
    exact Icc_subset_Icc le_rfl (by exact_mod_cast t.property.2)
  have hit := hi.mono_set hsub
  let p0 : ((Bool × Coord) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (true,noisyIndex j)
  let p1 : ((Bool × Coord) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (false,noisyIndex j)
  have hi0 : IntervalIntegrable
      (fun s : ℝ ↦ pairControl G hG c s.toNNReal ω (true,noisyIndex j))
      volume 0 (t : ℝ≥0) := ⟨p0.integrable_comp hit.1,p0.integrable_comp hit.2⟩
  have hi1 : IntervalIntegrable
      (fun s : ℝ ↦ pairControl G hG c s.toNNReal ω (false,noisyIndex j))
      volume 0 (t : ℝ≥0) := ⟨p1.integrable_comp hit.1,p1.integrable_comp hit.2⟩
  have he : (∫ s in Ioc 0 (t : ℝ≥0), -singleControl (coupledGround G c)
      (coupledGround_completed G hG c) s ω j ∂timeMeasure) =
      c.val * (∫ s in Ioc 0 (t : ℝ≥0), pairControl G hG c s ω (true,noisyIndex j)
        ∂timeMeasure) +
      couplingSine c * (∫ s in Ioc 0 (t : ℝ≥0),
        pairControl G hG c s ω (false,noisyIndex j) ∂timeMeasure) := by
    rw [setIntegral_Ioc_timeMeasure,setIntegral_Ioc_timeMeasure,setIntegral_Ioc_timeMeasure]
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _)]
    apply intervalIntegral.integral_congr
    intro s _
    exact (pairControl_coupled G hG c hc s.toNNReal ω j).symm
  simp only [coupledNoisyPaths,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [hw,hw,coupledGround_sources,he]
  ring

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
