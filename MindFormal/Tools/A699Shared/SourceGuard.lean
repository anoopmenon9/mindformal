import MindFormal.Tools.A699Shared.MovingGuard
import MindFormal.Tools.A699Shared.QuorumCounts
import MindFormal.Tools.A699Shared.SingleBrownian
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {I Ω : Type*} [Fintype I] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

omit [Fintype I] in
theorem source_scalar_guard [Finite I] (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hT0 : ∀ i s, s ∈ Icc (0 : ℝ) H → 0 ≤ T i s)
    (start χ guard need d : I → ℝ) (hs : ∀ i, 0 ≤ start i)
    (hχ : ∀ i, 0 < χ i) (hd : ∀ i, 0 < d i) (hsg : ∀ i, start i ≤ guard i)
    (hmargin : ∀ i, need i + d i ≤ guard i * Real.exp (-(ν : ℝ) * H)) (i : I) :
    (1 - keepPrice ν (χ i) H (d i)) * μ.real {ω | compactFirstHit H.coe_nonneg (guard i)
      (sourceMovingPaths hB H ν T hT start χ i ω) ≤ H} ≤
    μ.real {ω | need i ≤ sourceMovingPaths hB H ν T hT start χ i ω
      ⟨H, H.coe_nonneg, le_rfl⟩} := by
  let W := jointSourceVersion hB i
  have hc : ∀ ω, Continuous (fun t ↦ W t ω) := zeroBrownian_continuous (hB.brownian i)
  have hW := single_source_filtration (jointSourceVersion_ground hB) i
  have hp := moving_guard_endpoint hW hc hH hν (T i) (hT i) (hT0 i)
    (hs i) (hχ i) (hd i) (hsg i) (hmargin i)
  have hw : ∀ᵐ ω ∂μ, restrictScalar H (fun t ↦ χ i * W t ω) ((hc ω).const_mul (χ i)) =
      loadedCompactPath (χ i) H (sourcePaths hB H ω i) := by
    filter_upwards [jointSourceVersion_original hB, common_source_version hB,
      (hB.brownian i).eval_zero_ae_eq_zero] with ω hv hb h0
    ext t
    dsimp only [restrictScalar, loadedCompactPath, sourcePaths, ContinuousMap.coe_mk]
    simp only [Real.toNNReal_of_nonneg t.property.1, NNReal.mk]
    change χ i * jointSourceVersion hB i ⟨t, t.property.1⟩ ω =
      χ i * (continuousSource hB i ⟨t, t.property.1⟩ ω - continuousSource hB i 0 ω)
    rw [hv, hb, hb, h0, sub_zero]
  have hh : {ω | compactFirstHit H.coe_nonneg (guard i)
      (movingScalar H.coe_nonneg ν (T i) (hT i) (start i)
        (restrictScalar H (fun t ↦ χ i * W t ω) ((hc ω).const_mul (χ i)))) ≤ H} =ᵐ[μ]
      {ω | compactFirstHit H.coe_nonneg (guard i)
        (sourceMovingPaths hB H ν T hT start χ i ω) ≤ H} := by
    filter_upwards [hw] with ω he
    simp only [he, sourceMovingPaths]
  have he : {ω | need i ≤ movingScalar H.coe_nonneg ν (T i) (hT i) (start i)
      (restrictScalar H (fun t ↦ χ i * W t ω) ((hc ω).const_mul (χ i)))
        ⟨H, H.coe_nonneg, le_rfl⟩} =ᵐ[μ]
      {ω | need i ≤ sourceMovingPaths hB H ν T hT start χ i ω
        ⟨H, H.coe_nonneg, le_rfl⟩} := by
    filter_upwards [hw] with ω he
    simp only [he, sourceMovingPaths]
  rw [measureReal_congr hh, measureReal_congr he] at hp
  exact hp

/-- SF11 for heterogeneous independent comparisons. The lower arguments
are derived guarded passage probabilities. Independence of comparison
paths yields the Poisson-binomial tail at the common deadline. -/
theorem source_quorum_guard_bounds (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hT0 : ∀ i s, s ∈ Icc (0 : ℝ) H → 0 ≤ T i s)
    (start χ guard need d : I → ℝ) (hs : ∀ i, 0 ≤ start i)
    (hχ : ∀ i, 0 < χ i) (hd : ∀ i, 0 < d i) (hsg : ∀ i, start i ≤ guard i)
    (hmargin : ∀ i, need i + d i ≤ guard i * Real.exp (-(ν : ℝ) * H)) (m : ℕ) :
    poissonBinomial (fun i ↦ (1 - keepPrice ν (χ i) H (d i)) * μ.real
      {ω | compactFirstHit H.coe_nonneg (guard i)
        (sourceMovingPaths hB H ν T hT start χ i ω) ≤ H}) m ≤
      sourceQuorumProbability hB H ν T hT start χ need m ∧
    sourceQuorumProbability hB H ν T hT start χ need m ≤ poissonBinomial
      (fun i ↦ μ.real {ω | compactFirstHit H.coe_nonneg (need i)
        (sourceMovingPaths hB H ν T hT start χ i ω) ≤ H}) m := by
  have hb := sourceQuorum_count_bounds hB H ν T hT start χ need m
  have hg := source_scalar_guard hB hH hν T hT hT0 start χ guard need d hs hχ hd hsg hmargin
  refine ⟨le_trans ?_ hb.1, hb.2⟩
  apply poissonBinomial_mono _ (fun _ ↦ ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩) hg m
  intro i
  exact ⟨mul_nonneg (sub_nonneg.mpr (keepPrice_le_one _ _ _ _)) ENNReal.toReal_nonneg,
    (hg i).trans measureReal_le_one⟩

end
end MindFormal.A699Shared
