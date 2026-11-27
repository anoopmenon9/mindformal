import MindFormal.Tools.A617Settling.SimpleLimits
import MindFormal.Tools.A617Settling.LikelihoodLimit
set_option linter.style.header false

/-! Normalization of a continuous, jointly adapted, uniformly bounded
likelihood. The integral is the installed original-filtration integral.
The grid limit retains arbitrary observation times for the subsequent
change-of-measure argument. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

def boundedLikelihood (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (ω : Ω) : ℝ :=
  Real.exp ((itoVec hB T f : Ω → ℝ) ω - rowEnergyPath (finiteRow T f) T ω / 2)

def approxTime (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (D : Finset ℝ≥0) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : ℕ → ℝ≥0 :=
  bandTime (fun j ↦ (boundedApprox T f D K hK n j).val) T D

def approxValue (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (D : Finset ℝ≥0) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : ℕ → Ω → J → ℝ :=
  bandValue (fun j ↦ (boundedApprox T f D K hK n j).val) T D

def approxLength (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (D : Finset ℝ≥0) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : ℕ :=
  (bandGrid (fun j ↦ (boundedApprox T f D K hK n j).val) T D).card - 1

theorem boundedLikelihood_grid_limit (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (D : Finset ℝ≥0) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ Integrable (boundedLikelihood hB T f) μ ∧
      (∫ ω, boundedLikelihood hB T f ω ∂μ) = 1 ∧
      Tendsto (fun n ↦ eLpNorm
        (BrownianFiltration.gridExp B (approxTime T f D K hK (ns n))
          (approxValue T f D K hK (ns n)) 1 (approxLength T f D K hK (ns n)) -
            boundedLikelihood hB T f) 1 μ) atTop (𝓝 0) := by
  let V n j := boundedApprox T f D K hK n j
  have hv j : Tendsto (fun n ↦ emb μ T (V n j)) atTop (𝓝 (f j)) :=
    boundedApprox_tendsto T f D K hK hf j
  have hm := gridSum_tendsto hB T V f D hv
  have hq := gridEnergy_tendsto T V f D hv
  obtain ⟨p, hp, hmp⟩ := hm.exists_seq_tendsto_ae
  obtain ⟨q, hqmono, hqpq⟩ := (hq.comp hp.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨p ∘ q, hp.comp hqmono, ?_⟩
  apply normalized_grid_limit hB
    (fun n ↦ approxTime T f D K hK (p (q n)))
    (fun n ↦ gridOf.mono (bandGrid_nonempty _ _ _))
    (fun n ↦ approxValue T f D K hK (p (q n)))
    (fun n k ↦ measurable_bandValue _ _ _ k)
    (fun n ↦ approxLength T f D K hK (p (q n)))
    ((T : ℝ) * (Fintype.card J : ℝ) * K ^ 2)
  · intro n
    exact Eventually.of_forall fun ω ↦ gridBracket_bound _ T D hK
      (boundedApprox_bound T f D K hK (p (q n))) ω
  · filter_upwards [hmp] with ω hω
    exact hω.comp hqmono.tendsto_atTop
  · exact hqpq

theorem boundedLikelihood_normalized (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) :
    Integrable (boundedLikelihood hB T f) μ ∧
      (∫ ω, boundedLikelihood hB T f ω ∂μ) = 1 := by
  obtain ⟨_, _, hi, hm, _⟩ := boundedLikelihood_grid_limit hB T f ∅ K hK hf
  exact ⟨hi, hm⟩

end
end MindFormal.A617Settling
