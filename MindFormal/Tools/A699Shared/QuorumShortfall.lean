import MindFormal.Tools.A699Shared.QuorumCounts
import MindFormal.Tools.A699Shared.ScalarShortfall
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
theorem source_scalar_shortfall [Finite I] (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hT0 : ∀ i s, s ∈ Icc (0 : ℝ) H → 0 ≤ T i s)
    (start χ b : I → ℝ) (hs : ∀ i, 0 ≤ start i) (hχ : ∀ i, 0 < χ i)
    {d : ℝ} (hd : 0 < d) (i : I)
    (hshort : ∀ t : HorizonTime (H : ℝ), expConv ν (start i) (T i) t + d ≤ b i) :
    μ.real {ω | compactFirstHit H.coe_nonneg (b i)
      (sourceMovingPaths hB H ν T hT start χ i ω) ≤ H} ≤
      min 1 (2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν (χ i) H))) := by
  simp only [compactFirstHit_horizon_iff]
  apply scalar_shortfall_bound (hB.brownian i) H hH hν (hχ i) hd
    (sourceMovingPaths hB H ν T hT start χ i)
    (fun ω ↦ loadedCompactPath (χ i) H (sourcePaths hB H ω i)) (T i) (hT i) (hT0 i)
  · exact Eventually.of_forall fun ω ↦ movingScalar_dynamics H.coe_nonneg ν
      (T i) (hT i) (hs i) _
  · exact Eventually.of_forall fun ω ↦ movingScalar_initial H.coe_nonneg ν
      (T i) (hT i) (hs i) _
  · filter_upwards [common_source_version hB, (hB.brownian i).eval_zero_ae_eq_zero]
      with ω he h0 t
    rw [loadedCompactPath_zero, sub_zero]
    change χ i * (continuousSource hB i ⟨t, t.property.1⟩ ω - continuousSource hB i 0 ω) = _
    rw [he, he, h0, sub_zero]
  · exact hshort

/-- SF12's independent shortfall cost. Each scalar price is proved from
its full deterministic target reference, and independence is that of
the original comparison innovations. -/
theorem source_quorum_shortfall (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hT0 : ∀ i s, s ∈ Icc (0 : ℝ) H → 0 ≤ T i s)
    (start b : I → ℝ) (hs : ∀ i, 0 ≤ start i)
    {χ d : ℝ} (hχ : 0 < χ) (hd : 0 < d) (m : ℕ)
    (hshort : ∀ i, ∀ t : HorizonTime (H : ℝ), expConv ν (start i) (T i) t + d ≤ b i) :
    sourceQuorumProbability hB H ν T hT start (fun _ ↦ χ) b m ≤
      min 1 ((Fintype.card I).choose m *
        (min 1 (2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν χ H)))) ^ m) := by
  let X := sourceMovingPaths hB H ν T hT start (fun _ ↦ χ)
  have hi := independent_path_hits H X
    (sourceMovingPaths_measurable hB H ν T hT start (fun _ ↦ χ))
    (sourceMovingPaths_independent hB H ν T hT start (fun _ ↦ χ)) b
  exact (measureReal_mono (quorum_count_sandwich H X b m).2).trans
    (independent_count_union_bound μ _ hi
      (fun i ↦ source_scalar_shortfall hB hH hν T hT hT0 start (fun _ ↦ χ) b hs
        (fun _ ↦ hχ) hd i (hshort i)) m)

omit [Fintype I] in
/-- The exact simultaneous-event function decreases with the requested
count. This makes no monotonicity claim for the combinatorial bound. -/
theorem source_quorum_count_mono (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) {m k : ℕ} (hkm : k ≤ m) :
    sourceQuorumProbability hB H ν T hT start χ b m ≤
      sourceQuorumProbability hB H ν T hT start χ b k :=
  measureReal_mono fun _ hω ↦ compactQuorum_count_mono _ _ hkm hω

omit [Fintype I] in
/-- Same-noise comparison proves monotonicity in full target histories
and entering activities, with the represented member set fixed. -/
theorem source_quorum_mono (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T U : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hU : ∀ i, IntervalIntegrable (U i) volume 0 H)
    (a b χ level : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, a i ≤ b i) (hTU : ∀ i, ∀ t : HorizonTime (H : ℝ), T i t ≤ U i t)
    (m : ℕ) : sourceQuorumProbability hB H ν T hT a χ level m ≤
      sourceQuorumProbability hB H ν U hU b χ level m := by
  exact measureReal_mono fun ω hω ↦ compactQuorum_mono level m
    (fun i t ↦ movingScalar_mono H.coe_nonneg ν (T i) (U i) (hT i) (hU i)
      (ha i) (hb i) (hab i) _ (hTU i) t) hω

end
end MindFormal.A699Shared
