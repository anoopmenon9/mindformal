import MindFormal.Tools.A699Shared.LiftMeasurable
import MindFormal.Tools.A699Shared.ReferenceRace
import MindFormal.Tools.A699Shared.SingleBrownian
import MindFormal.Tools.ReflectedOU.Endpoint
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

def sourceGridIncrements (hB : BrownianFiltration μ ℱ B)
    (ν : ℝ) (χ : I → ℝ) (H : ℝ≥0) {n : ℕ}
    (t : Fin (n + 1) → HorizonTime (H : ℝ)) (i : I) (ω : Ω) (k : Fin n) : ℝ :=
  lift H.coe_nonneg ν (loadedCompactPath (χ i) H (sourcePaths hB H ω i)) (t k.succ) -
    lift H.coe_nonneg ν (loadedCompactPath (χ i) H (sourcePaths hB H ω i)) (t k.castSucc)

omit [IsProbabilityMeasure μ] in
theorem sourceGridIncrements_independent (hB : BrownianFiltration μ ℱ B)
    (ν : ℝ) (χ : I → ℝ) (H : ℝ≥0) {n : ℕ}
    (t : Fin (n + 1) → HorizonTime (H : ℝ)) :
    iIndepFun (sourceGridIncrements hB ν χ H t) μ := by
  refine (A617Settling.sourcePaths_independent hB H).comp
    (fun i w (k : Fin n) ↦ lift H.coe_nonneg ν (loadedCompactPath (χ i) H w) (t k.succ) -
      lift H.coe_nonneg ν (loadedCompactPath (χ i) H w) (t k.castSucc)) ?_
  intro i
  apply Measurable.of_eval
  intro k
  exact (((ContinuousMap.measurable_eval (t k.succ)).sub
    (ContinuousMap.measurable_eval (t k.castSucc))).comp
      (lift_measurable H.coe_nonneg ν)).comp (loadedCompactPath_measurable (χ i) H)

theorem sourceGridIncrements_hasLaw (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ} (hν : 0 < ν) (χ : I → ℝ) (hχ : ∀ i, 0 < χ i)
    (H : ℝ≥0) {n : ℕ} (t : Fin (n + 1) → HorizonTime (H : ℝ)) (ht : Monotone t)
    (i : I) :
    HasLaw (sourceGridIncrements hB ν χ H t i)
      (Measure.pi fun k : Fin n ↦ gaussianReal 0
        (clockNN hν (χ i) ⟨t k.succ, (t k.succ).property.1⟩ -
          clockNN hν (χ i) ⟨t k.castSucc, (t k.castSucc).property.1⟩)) μ := by
  let W := continuousSource hB i
  have he : ∀ᵐ ω ∂μ, ∀ u, W u ω = B i u ω := by
    filter_upwards [common_source_version hB] with ω hω u
    exact hω i u
  have hW := clockBrownian_version (single_source_filtration hB i) hν (hχ i)
    (continuousSource_continuous hB i) he
  let c (k : Fin (n + 1)) := clockNN hν (χ i) ⟨t k, (t k).property.1⟩
  have hcm : Monotone c := fun _ _ hab ↦
    (clockNN_strictMono hν (hχ i)).monotone (ht hab)
  have hl (k : Fin n) : HasLaw
      (fun ω ↦ clockBrownian hν (hχ i) W (c k.succ) ω -
        clockBrownian hν (hχ i) W (c k.castSucc) ω)
      (gaussianReal 0 (c k.succ - c k.castSucc)) μ := by
    have hh := hW.hasLaw_sub (c k.succ) (c k.castSucc)
    have hv : nndist (c k.succ : ℝ) (c k.castSucc : ℝ) = c k.succ - c k.castSucc := by
      apply NNReal.coe_injective
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg, NNReal.coe_sub]
      · exact hcm (Fin.castSucc_le_succ k)
      · exact sub_nonneg.mpr (hcm (Fin.castSucc_le_succ k))
    convert hh using 1
    congr 1
    exact hv.symm
  have h := (hW.hasIndepIncrements n c hcm).hasLaw_pi hl
  apply h.congr
  filter_upwards [] with ω
  funext k
  unfold sourceGridIncrements
  rw [loadedCompactPath_source, lift_loadedPath, lift_loadedPath,
    integralProcess_clock hν (hχ i), integralProcess_clock hν (hχ i)]

/-- Every finite grid of integrating-factor increments has the full
product Gaussian law. Both temporal and cross-member independence are
derived from the original joint Brownian sources. -/
theorem sourceGridIncrements_joint_law (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ} (hν : 0 < ν) (χ : I → ℝ) (hχ : ∀ i, 0 < χ i)
    (H : ℝ≥0) {n : ℕ} (t : Fin (n + 1) → HorizonTime (H : ℝ)) (ht : Monotone t) :
    letI := Fintype.ofFinite I
    HasLaw (fun ω i ↦ sourceGridIncrements hB ν χ H t i ω)
      (Measure.pi fun i ↦ Measure.pi fun k : Fin n ↦ gaussianReal 0
        (clockNN hν (χ i) ⟨t k.succ, (t k.succ).property.1⟩ -
          clockNN hν (χ i) ⟨t k.castSucc, (t k.castSucc).property.1⟩)) μ := by
  let := Fintype.ofFinite I
  exact (sourceGridIncrements_independent hB ν χ H t).hasLaw_pi
    (sourceGridIncrements_hasLaw hB hν χ hχ H t ht)

end
end MindFormal.A699Shared
