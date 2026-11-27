import MindFormal.Tools.A699Shared.ScalarElapsed
import MindFormal.Tools.A699Shared.SourceInitial
import MindFormal.Tools.A699Shared.CutBrownian
import MindFormal.Tools.A699Shared.DependentQuorum
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

/-- SF14's conditional block estimate on the whole retained information
at an arbitrary finite stopping cut. The reference members start at zero;
their order below the continuing actual members is proved from the
equations. Its endpoint count has the explicit heterogeneous Gaussian
probability. No independence of physical blocks or reset is assumed. -/
theorem quorum_conditional_block_failure (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν) (χ b : I → ℝ)
    (hχ : ∀ i, 0 < χ i) (hb : ∀ i, 0 < b i) (m : ℕ)
    (W : I → ℝ≥0 → Ω → ℝ) (hcW : ∀ i ω, Continuous (fun t ↦ W i t ω))
    (hW : ∀ᵐ ω ∂μ, ∀ i t, W i t ω = B i t ω)
    (X T : ℝ≥0 → Ω → I → ℝ) (hcX : ∀ ω, Continuous (fun t ↦ X t ω))
    (hx : ∀ᵐ ω ∂μ, ∀ i, ∀ K : ℝ≥0, ScalarDynamics K.coe_nonneg
      (restrictScalar K (fun t ↦ X t ω i) ((continuous_apply i).comp (hcX ω)))
      (restrictScalar K (fun t ↦ χ i * W i t ω) ((hcW i ω).const_mul (χ i)))
      (fun s ↦ ν * (T s.toNNReal ω i - X s.toNNReal ω i)))
    (hT : ∀ᵐ ω ∂μ, ∀ i t, 0 ≤ T t ω i)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    μ.real {ω | ω ∈ A ∧ ((τ ω + H : ℝ≥0) : WithTop ℝ≥0) < quorumHit X b m ω} ≤
      μ.real A * (1 - poissonBinomial (fun i ↦ zeroEndpointProbability ν (χ i) (b i) H) m) := by
  let hC := cut_brownian_ground hB hτ
  let P := fun i ω ↦ referencePath ν (χ i) H (sourcePaths hC H ω i)
  let S := countEvent (fun i ↦ {ω | b i ≤ P i ω ⟨H, H.coe_nonneg, le_rfl⟩}) m
  have hs : MeasurableSet S := countEvent_measurable _ (fun i ↦
    measurableSet_le measurable_const ((ContinuousMap.measurable_eval _).comp
      ((referencePath_measurable ν (χ i) H).comp
        ((measurable_pi_apply i).comp (sourcePaths_measurable hC H))))) m
  have hp := source_zero_count hC hH hν χ b hχ hb m
  have hA' : MeasurableSet[cutFiltration hτ 0] A := by rwa [cutFiltration_zero]
  have hm : μ.real (A ∩ S) = μ.real A *
      poissonBinomial (fun i ↦ zeroEndpointProbability ν (χ i) (b i) H) m :=
    (hp.2 A hA').trans (congrArg (μ.real A * ·) hp.1)
  have hsuccess : ∀ᵐ ω ∂μ, ω ∈ S → quorumHit X b m ω ≤ (τ ω + H : ℝ≥0) := by
    filter_upwards [hx, hT, hW, common_source_version hC, cutBrownian_original hB τ]
      with ω hx hT hW hsource hcut hω
    have hle (i : I) : P i ω ⟨H, H.coe_nonneg, le_rfl⟩ ≤ X (τ ω + H) ω i := by
      have hd : loadedCompactPath (χ i) H (sourcePaths hC H ω i) =
          restrictScalar H (fun t ↦ χ i * W i (τ ω + t) ω - χ i * W i (τ ω) ω)
            ((((hcW i ω).const_mul (χ i)).comp
              (continuous_const.add continuous_id)).sub continuous_const) := by
        ext t
        change χ i * (continuousSource hC i ⟨t, t.property.1⟩ ω -
          continuousSource hC i 0 ω) =
            χ i * W i (τ ω + t.val.toNNReal) ω - χ i * W i (τ ω) ω
        rw [hsource, hsource, hcut, hcut, hW, hW]
        simp only [add_zero, sub_self, sub_zero, Real.toNNReal_of_nonneg t.property.1, NNReal.mk]
        ring
      have hl := scalar_elapsed_zero_lower (fun t ↦ X t ω i) (fun t ↦ χ i * W i t ω)
        (fun t ↦ T t ω i) ((continuous_apply i).comp (hcX ω))
        ((hcW i ω).const_mul (χ i)) ν (hx i) (hT i) (τ ω) H
      change scalarOU H.coe_nonneg ν 0 0 (loadedCompactPath (χ i) H
        (sourcePaths hC H ω i)) _ ≤ _
      rw [hd]
      exact hl
    apply (quorumHit_le_iff X b m ω (hcX ω) (τ ω + H)).mpr
    refine ⟨τ ω + H, le_rfl, ?_⟩
    exact hω.trans (quorumCount_mono hle)
  have hf : μ.real {ω | ω ∈ A ∧ ((τ ω + H : ℝ≥0) : WithTop ℝ≥0) < quorumHit X b m ω} ≤
      μ.real (A \ S) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hsuccess] with ω hω hfail
    exact ⟨hfail.1, fun hS ↦ not_le_of_gt hfail.2 (hω hS)⟩
  have he := measureReal_inter_add_sdiff (μ := μ) (s := A) hs
  rw [hm] at he
  nlinarith

end
end MindFormal.A699Shared
