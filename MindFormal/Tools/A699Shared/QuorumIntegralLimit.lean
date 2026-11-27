import MindFormal.Tools.A699Shared.GaussianQuorumIntegral
import MindFormal.Tools.A699Shared.MovingQuorum
import MindFormal.Tools.A699Shared.JointSourceVersion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem sourceMovingDriver_jointVersion (hB : BrownianFiltration μ ℱ B)
    (H ν : ℝ≥0) (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ : I → ℝ) :
    ∀ᵐ ω ∂μ, sourceMovingDriver hB H ν T hT start χ ω =
      movingQuorumDriver H ν T hT start χ
        (fun i ω ↦ zeroBrownian_continuous (hB.brownian i) ω) ω := by
  filter_upwards [common_source_version hB, jointSourceVersion_original hB] with ω hw hc
  funext i
  have he : loadedCompactPath (χ i) H (sourcePaths hB H ω i) =
      loadedPath (χ i) (zeroBrownian_continuous (hB.brownian i)) H ω := by
    rw [loadedCompactPath_source]
    ext t
    change χ i * (continuousSource hB i ⟨t, t.property.1⟩ ω - continuousSource hB i 0 ω) =
      χ i * (jointSourceVersion hB i ⟨t, t.property.1⟩ ω - jointSourceVersion hB i 0 ω)
    rw [hw, hw, hc, hc]
  exact congrArg (fun w ↦ A617Judgment.weightedTarget H.coe_nonneg ν (start i) (T i) (hT i) +
    lift H.coe_nonneg ν w) he

theorem sourceMovingQuorum_closed_strict (hB : BrownianFiltration μ ℱ B)
    {ν H : ℝ≥0} (hν : 0 < ν) (hH : 0 < H) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hTn : ∀ i t, t ∈ Icc (0 : ℝ) H → 0 ≤ T i t)
    (start χ b : I → ℝ) (hs : ∀ i, 0 ≤ start i) (hχ : ∀ i, 0 < χ i) (hb : ∀ i, 0 < b i)
    (m : ℕ) :
    ∀ᵐ ω ∂μ,
      (∃ t : HorizonTime (H : ℝ), ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s,
        b i ≤ liftedActivity ν (sourceMovingDriver hB H ν T hT start χ ω i) t) ↔
      ∃ t : HorizonTime (H : ℝ), ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s,
        b i < liftedActivity ν (sourceMovingDriver hB H ν T hT start χ ω i) t := by
  have hh := movingQuorum_closed_strict (jointSourceVersion_ground hB)
    hν hH T hT hTn start χ b hs hχ hb
    (fun i ω ↦ zeroBrownian_continuous (hB.brownian i) ω)
    (fun i ω ↦ zeroBrownian_zero (hB.brownian i) ω) m
  filter_upwards [hh, sourceMovingDriver_jointVersion hB H ν T hT start χ] with ω hω he
  simpa only [he, liftedActivity] using hω

omit [Finite I] [IsProbabilityMeasure μ] in
theorem sourceMovingDriver_formula (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start χ : I → ℝ)
    (hs : ∀ i, 0 ≤ start i) (ω : Ω) (i : I) (t : HorizonTime (H : ℝ)) :
    movingScalar H.coe_nonneg ν (T i) (hT i) (start i)
      (loadedCompactPath (χ i) H (sourcePaths hB H ω i)) t =
        liftedActivity ν (sourceMovingDriver hB H ν T hT start χ ω i) t := by
  exact movingScalar_reflected H.coe_nonneg ν (T i) (hT i) (hs i) _
    (by rw [loadedCompactPath_source, loadedPath_zero]) t

/-- The simultaneous weak-threshold hit probability of the constructed
moving-target reflected comparisons. Individual first hits are not used
in its definition. -/
def sourceQuorumProbability (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) (m : ℕ) : ℝ :=
  μ.real {ω | ∃ t : HorizonTime (H : ℝ), ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s,
    b i ≤ movingScalar H.coe_nonneg ν (T i) (hT i) (start i)
      (loadedCompactPath (χ i) H (sourcePaths hB H ω i)) t}

/-- SF9's explicit finite Gaussian integral on the dyadic grid. The
integration domain encodes survival at every grid time, and the integrand
is the product of the individual Gaussian increment densities. -/
def gaussianQuorumSurvival {ν : ℝ≥0} (hν : 0 < ν) (H : ℝ≥0)
    (T : I → ℝ → ℝ) (start χ b : I → ℝ) (m d : ℕ) : ℝ :=
  letI := Fintype.ofFinite I
  let t := dyadicPoint H.coe_nonneg d
  let a := fun i k ↦ start i + ν * ∫ s in (0 : ℝ)..(t k : ℝ),
    Real.exp ((ν : ℝ) * s) * T i s
  let v := fun i (k : Fin (2 ^ d)) ↦
    clockNN (show (0 : ℝ) < ν from hν) (χ i) ⟨t k.succ, (t k.succ).property.1⟩ -
      clockNN (show (0 : ℝ) < ν from hν) (χ i) ⟨t k.castSucc, (t k.castSucc).property.1⟩
  ∫ z in {z : I → Fin (2 ^ d) → ℝ | ¬finiteGridQuorum ν (fun k ↦ t k)
    (fun i ↦ gridPrimitive (a i) (z i)) b m},
    ∏ i, ∏ k, gaussianPDFReal 0 (v i k) (z i k)

/-- SF9, including the weak-threshold boundary. This is the exact
Gaussian integral limit for arbitrary heterogeneous starts, positive
norms, levels and deterministic integrable nonnegative targets. All
boundary and independence arguments are derived on this ground; no
completeness or usual-filtration assumption is added. -/
theorem quorum_gaussian_integral_limit (hB : BrownianFiltration μ ℱ B)
    {ν H : ℝ≥0} (hν : 0 < ν) (hH : 0 < H) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hTn : ∀ i t, t ∈ Icc (0 : ℝ) H → 0 ≤ T i t)
    (start χ b : I → ℝ) (hs : ∀ i, 0 ≤ start i) (hχ : ∀ i, 0 < χ i) (hb : ∀ i, 0 < b i)
    (m : ℕ) :
    Tendsto (gaussianQuorumSurvival hν H T start χ b m) atTop
      (𝓝 (1 - sourceQuorumProbability hB H ν T hT start χ b m)) := by
  have hh := sampledQuorum_survival_limit μ (ν : ℝ) (dyadicGrid H.coe_nonneg)
    (dyadicGrid_monotone H.coe_nonneg) (dyadicGrid_dense (show (0 : ℝ) < H from hH))
    (sourceMovingDriver hB H ν T hT start χ)
    (sourceMovingDriver_measurable hB H ν T hT start χ) b m
    (sourceMovingQuorum_closed_strict hB hν hH T hT hTn start χ b hs hχ hb m)
  have he (d : ℕ) : μ.real {ω | ¬sampledQuorum ν (dyadicGrid H.coe_nonneg d)
      (sourceMovingDriver hB H ν T hT start χ ω) b m} =
      gaussianQuorumSurvival hν H T start χ b m d :=
    sampledQuorum_gaussian_integral hB hν χ hχ H T hT start b m (dyadicPoint H.coe_nonneg d)
      (dyadicPoint_strictMono (show (0 : ℝ) < H from hH) d) (dyadicPoint_zero H.coe_nonneg d)
  simp_rw [he] at hh
  simpa only [sourceQuorumProbability,
    sourceMovingDriver_formula hB H ν T hT start χ hs] using hh

omit [Finite I] [IsProbabilityMeasure μ] in
theorem sourceQuorumProbability_nonneg (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) (m : ℕ) : 0 ≤ sourceQuorumProbability hB H ν T hT start χ b m :=
  ENNReal.toReal_nonneg

omit [Finite I] in
theorem sourceQuorumProbability_zero (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) : sourceQuorumProbability hB H ν T hT start χ b 0 = 1 := by
  have he : {ω | ∃ t : HorizonTime (H : ℝ), ∃ s : Finset I, s.card = 0 ∧ ∀ i ∈ s,
      b i ≤ movingScalar H.coe_nonneg ν (T i) (hT i) (start i)
        (loadedCompactPath (χ i) H (sourcePaths hB H ω i)) t} = univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact ⟨⟨0, le_rfl, H.coe_nonneg⟩, ∅, rfl, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  change μ.real _ = 1
  rw [he, probReal_univ]

omit [IsProbabilityMeasure μ] in
theorem sourceQuorumProbability_tooMany (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) {m : ℕ} (hm : Nat.card I < m) :
    sourceQuorumProbability hB H ν T hT start χ b m = 0 := by
  let := Fintype.ofFinite I
  have he : {ω | ∃ t : HorizonTime (H : ℝ), ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s,
      b i ≤ movingScalar H.coe_nonneg ν (T i) (hT i) (start i)
        (loadedCompactPath (χ i) H (sourcePaths hB H ω i)) t} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨_, s, hsm, _⟩
    have hs := Finset.card_le_univ s
    rw [hsm, ← Nat.card_eq_fintype_card] at hs
    exact (not_le_of_gt hm) hs
  change μ.real _ = 0
  rw [he, measureReal_empty]

end
end MindFormal.A699Shared
