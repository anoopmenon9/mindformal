import MindFormal.Tools.A699Shared.CountMonotone
import MindFormal.Tools.A699Shared.CountBounds
import MindFormal.Tools.A699Shared.QuorumComparison
import MindFormal.Tools.A699Shared.QuorumIntegralLimit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {I Ω : Type*} [Fintype I] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem independent_preimages {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (X : ∀ i, Ω → Y i) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (E : ∀ i, Set (Y i)) (hE : ∀ i, MeasurableSet (E i)) :
    iIndepSet (fun i ↦ X i ⁻¹' E i) μ :=
  (iIndepSet_iff_meas_biInter (fun i ↦ (hE i).preimage (hX i))).mpr
    fun s ↦ hi.measure_inter_preimage_eq_mul s (fun i _ ↦ hE i)

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem independent_path_hits (H : ℝ≥0) (X : I → Ω → C(HorizonTime (H : ℝ), ℝ))
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (b : I → ℝ) :
    iIndepSet (fun i ↦ {ω | compactFirstHit H.coe_nonneg (b i) (X i ω) ≤ H}) μ :=
  independent_preimages X hX hi _ fun i ↦
    measurableSet_le (compactFirstHit_measurable H.coe_nonneg (b i)) measurable_const

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem independent_path_endpoints (H : ℝ≥0) (X : I → Ω → C(HorizonTime (H : ℝ), ℝ))
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (b : I → ℝ) :
    iIndepSet (fun i ↦ {ω | b i ≤ X i ω ⟨H, H.coe_nonneg, le_rfl⟩}) μ :=
  independent_preimages X hX hi _ fun _ ↦
    measurableSet_le measurable_const (ContinuousMap.measurable_eval _)

omit [MeasurableSpace Ω] in
theorem quorum_count_sandwich (H : ℝ≥0) (X : I → Ω → C(HorizonTime (H : ℝ), ℝ))
    (b : I → ℝ) (m : ℕ) :
    countEvent (fun i ↦ {ω | b i ≤ X i ω ⟨H, H.coe_nonneg, le_rfl⟩}) m ⊆
        {ω | compactQuorum (fun i ↦ X i ω) b m} ∧
    {ω | compactQuorum (fun i ↦ X i ω) b m} ⊆
        countEvent (fun i ↦ {ω | compactFirstHit H.coe_nonneg (b i) (X i ω) ≤ H}) m := by
  constructor
  · intro ω hω
    obtain ⟨s, hs, hm⟩ := Finset.exists_subset_card_eq hω
    exact ⟨⟨H, H.coe_nonneg, le_rfl⟩, s, hm,
      fun i hi ↦ (Finset.mem_filter.mp (hs hi)).2⟩
  · rintro ω ⟨t, s, hsm, hs⟩
    change m ≤ (successes _ ω).card
    rw [← hsm]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (compactFirstHit_le_of_hit H.coe_nonneg (b i) (X i ω) t (hs i hi)).trans
        (horizonClock_le_horizon H t)⟩

/-- Simultaneous quorum lies between the count of high endpoints and
the count of individual first passages. The latter is only an upper
bound. Both count probabilities are explicitly evaluated. -/
theorem independent_quorum_count_bounds (H : ℝ≥0)
    (X : I → Ω → C(HorizonTime (H : ℝ), ℝ)) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (b : I → ℝ) (m : ℕ) :
    poissonBinomial (fun i ↦ μ.real {ω | b i ≤ X i ω ⟨H, H.coe_nonneg, le_rfl⟩}) m ≤
      μ.real {ω | compactQuorum (fun i ↦ X i ω) b m} ∧
    μ.real {ω | compactQuorum (fun i ↦ X i ω) b m} ≤
      poissonBinomial (fun i ↦ μ.real {ω | compactFirstHit H.coe_nonneg (b i) (X i ω) ≤ H}) m := by
  constructor
  · have he := independent_count μ _ (fun i ↦ measurableSet_le measurable_const
      ((ContinuousMap.measurable_eval _).comp (hX i))) (independent_path_endpoints H X hX hi b) m
    exact he.symm.le.trans (measureReal_mono (quorum_count_sandwich H X b m).1)
  · have he := independent_count μ _ (fun i ↦ measurableSet_le
      ((compactFirstHit_measurable H.coe_nonneg (b i)).comp (hX i)) measurable_const)
        (independent_path_hits H X hX hi b) m
    exact (measureReal_mono (quorum_count_sandwich H X b m).2).trans he.le

variable {ℱ : Filtration ℝ≥0 mΩ} {B : I → ℝ≥0 → Ω → ℝ}

def sourceMovingPaths (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ : I → ℝ) (i : I) (ω : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  movingScalar H.coe_nonneg ν (T i) (hT i) (start i)
    (loadedCompactPath (χ i) H (sourcePaths hB H ω i))

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem sourceMovingPaths_measurable [Finite I] (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ : I → ℝ) (i : I) : Measurable (sourceMovingPaths hB H ν T hT start χ i) :=
  (movingScalar_measurable H.coe_nonneg ν (T i) (hT i) (start i)).comp
    ((loadedCompactPath_measurable (χ i) H).comp
      ((measurable_pi_apply i).comp (sourcePaths_measurable hB H)))

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem sourceMovingPaths_independent [Finite I]
    (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ : I → ℝ) : iIndepFun (sourceMovingPaths hB H ν T hT start χ) μ :=
  (A617Settling.sourcePaths_independent hB H).comp
    (fun i w ↦ movingScalar H.coe_nonneg ν (T i) (hT i) (start i) (loadedCompactPath (χ i) H w))
    (fun i ↦ (movingScalar_measurable H.coe_nonneg ν (T i) (hT i) (start i)).comp
      (loadedCompactPath_measurable (χ i) H))

/-- The heterogeneous comparison function inherits count and endpoint
bounds from the actual independent original innovations. -/
theorem sourceQuorum_count_bounds (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) (m : ℕ) :
    poissonBinomial (fun i ↦ μ.real {ω | b i ≤ sourceMovingPaths hB H ν T hT start χ i ω
      ⟨H, H.coe_nonneg, le_rfl⟩}) m ≤ sourceQuorumProbability hB H ν T hT start χ b m ∧
    sourceQuorumProbability hB H ν T hT start χ b m ≤ poissonBinomial
      (fun i ↦ μ.real {ω | compactFirstHit H.coe_nonneg (b i)
        (sourceMovingPaths hB H ν T hT start χ i ω) ≤ H}) m :=
  independent_quorum_count_bounds H _ (sourceMovingPaths_measurable hB H ν T hT start χ)
    (sourceMovingPaths_independent hB H ν T hT start χ) b m

end
end MindFormal.A699Shared
