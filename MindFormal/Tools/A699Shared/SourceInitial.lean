import MindFormal.Tools.A699Shared.QuorumCounts
import MindFormal.Tools.A699Shared.SingleBrownian
import MindFormal.Tools.ReflectedOU.Consequences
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

omit [IsProbabilityMeasure μ] [Fintype I] in
/-- The measurable compact source family is independent of the entire
initial information. This also applies to the full filtration after a
finite stopping cut, without a completion assumption. -/
theorem sourcePaths_initial_indep [Finite I] (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) :
    Indep (ℱ 0) (MeasurableSpace.comap (sourcePaths hB H) inferInstance) μ := by
  let F := fun ω (p : I × ℝ≥0) ↦ B p.1 (0 + p.2) ω - B p.1 0 ω
  let X := fun ω (p : I × ℝ≥0) ↦ continuousSource hB p.1 p.2 ω
  have hi : @IndepFun Ω Ω (I × ℝ≥0 → ℝ) mΩ (ℱ 0) inferInstance id F μ := by
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hB.future_independent 0
  have he : F =ᵐ[μ] X := by
    filter_upwards [common_source_version hB,
      ae_all_iff.mpr fun i ↦ (hB.brownian i).eval_zero_ae_eq_zero] with ω hv hz
    funext p
    simp only [F, X, zero_add, hz, sub_zero, hv]
  have hx : Indep (ℱ 0) (MeasurableSpace.comap X inferInstance) μ := by
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hi.congr EventuallyEq.rfl he
  apply indep_of_indep_of_le_right hx
  let : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  apply Measurable.comap_le
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply (i, t.val)).comp (comap_measurable X)

def zeroEndpointProbability (ν : ℝ≥0) (χ b : ℝ) (H : ℝ≥0) : ℝ :=
  ReflectedOU.erfc (b / (Real.sqrt 2 * ReflectedOU.chi ν χ H))

omit [Fintype I] in
theorem source_zero_endpoint_probability [Finite I] (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν) {χ b : ℝ} (hχ : 0 < χ) (hb : 0 < b)
    (i : I) :
    μ.real {ω | b ≤ referencePath ν χ H (sourcePaths hB H ω i)
      ⟨H, H.coe_nonneg, le_rfl⟩} = zeroEndpointProbability ν χ b H := by
  have hc : ∀ ω, Continuous (fun t ↦ continuousSource hB i t ω) :=
    continuousSource_continuous hB i
  have he : ∀ᵐ ω ∂μ, ∀ t, continuousSource hB i t ω = B i t ω :=
    (common_source_version hB).mono fun _ h ↦ h i
  have hp := (ReflectedOU.endpoint_consequences (single_source_filtration hB i)
    hν hχ hc (continuousSource_measurable hB i) he hH hb).2.2.1
  exact hp

/-- Independent zero-start, zero-target endpoints give the explicit
Poisson-binomial block probability, and are independent of all entering
information. No physical states are reset in this reference calculation. -/
theorem source_zero_count (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν) (χ b : I → ℝ)
    (hχ : ∀ i, 0 < χ i) (hb : ∀ i, 0 < b i) (m : ℕ) :
    let S := countEvent (fun i ↦ {ω | b i ≤ referencePath ν (χ i) H
      (sourcePaths hB H ω i) ⟨H, H.coe_nonneg, le_rfl⟩}) m
    μ.real S = poissonBinomial (fun i ↦ zeroEndpointProbability ν (χ i) (b i) H) m ∧
      ∀ A : Set Ω, MeasurableSet[ℱ 0] A → μ.real (A ∩ S) = μ.real A * μ.real S := by
  intro S
  let P := fun i ω ↦ referencePath ν (χ i) H (sourcePaths hB H ω i)
  have hm (i : I) : Measurable (P i) := (referencePath_measurable ν (χ i) H).comp
    ((measurable_pi_apply i).comp (sourcePaths_measurable hB H))
  have hi : iIndepFun P μ := (A617Settling.sourcePaths_independent hB H).comp
    (fun i ↦ referencePath ν (χ i) H) (fun i ↦ referencePath_measurable ν (χ i) H)
  constructor
  · have hp := independent_count μ _ (fun i ↦ measurableSet_le measurable_const
      ((ContinuousMap.measurable_eval _).comp (hm i)))
        (independent_path_endpoints H P hm hi b) m
    change μ.real S = _ at hp
    rw [hp]
    congr 1
    funext i
    exact source_zero_endpoint_probability hB hH hν (hχ i) (hb i) i
  · intro A hA
    let Y := sourcePaths hB H
    have hs : MeasurableSet[MeasurableSpace.comap Y inferInstance] S := by
      let : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
      apply countEvent_measurable
      intro i
      apply measurableSet_le measurable_const
      exact (ContinuousMap.measurable_eval _).comp ((referencePath_measurable ν (χ i) H).comp
        ((measurable_pi_apply i).comp (comap_measurable Y)))
    exact congrArg ENNReal.toReal
      (((sourcePaths_initial_indep hB H).indepSet_of_measurableSet hA hs).measure_inter_eq_mul)
      |>.trans ENNReal.toReal_mul

end
end MindFormal.A699Shared
