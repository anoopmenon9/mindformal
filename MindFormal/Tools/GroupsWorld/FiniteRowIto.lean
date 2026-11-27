import MindFormal.Tools.GroupsWorld.FiniteStieltjes
import MindFormal.Tools.GroupsWorld.FiniteStateBrackets
import MindFormal.Tools.GroupsWorld.FiniteRowRiemann
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Finite-state C² Itô on the original countable-source integral, with a
bounded gradient. The finite-variation term is Stieltjes, not a presumed
time density. State localization removes the explicit gradient bound. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [DecidableEq I] [Countable J]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

theorem finiteRowIto_boundedGradient (hB : BrownianFiltration μ ℱ B)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J)
    (c : Ω → I → ℝ) (A : I → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → I → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s i, X s ω i = c ω i + A i s ω + rowCont hB T (f i) s ω)
    (hc : Measurable c) (hA : ∀ i s, Measurable (A i s))
    (hAc : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A i s ω) (Icc 0 T))
    (hAv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T))
    (hp : IsStronglyPredictable ℱ X) (hXc : ∀ᵐ ω ∂μ, Continuous fun s ↦ X s ω)
    {C : ℝ} (hC : ∀ i s ω, |stateFirst F (X s ω) i| ≤ C) :
    ∀ᵐ ω ∂μ, F (X T ω) - F (X 0 ω) =
      finiteStieltjes F (fun s ↦ X s ω) (fun s i ↦ A i s ω) T +
        finiteStochasticTerm hB T hF hp hC f ω + (1 / 2 : ℝ) * finiteCovarianceTerm F T f X ω := by
  have hM := (finiteRowRiemann_tendsto hB T hF hp hXc hC f).comp
    (tendsto_add_atTop_nat 1)
  have hW := finiteSecondSum_tendsto hB hF T f c A X hX hc hA hAc hAv
    (fun s ↦ ((hp.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable) hXc
  have hQ := finiteSquareSum_tendsto hB T f c A X hX hc hA hAc hAv
  obtain ⟨n₁, hn₁, h1⟩ := hM.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, h2⟩ := (hW.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨n₃, hn₃, h3⟩ := (hQ.comp (hn₁.comp hn₂).tendsto_atTop).exists_seq_tendsto_ae
  let ν : ℕ → ℕ := fun n ↦ n₁ (n₂ (n₃ n)) + 1
  have hν : Tendsto ν atTop atTop := (tendsto_add_atTop_nat 1).comp
    (hn₁.tendsto_atTop.comp (hn₂.tendsto_atTop.comp hn₃.tendsto_atTop))
  have hMsumeq (n : ℕ) (ω : Ω) :
      (∑ i, rowRiemannSum (rowCont hB T (f i)) (stateGradientProcess F X i) T n ω) =
        finiteFirstSum F (fun s ↦ X s ω) (fun s i ↦ rowCont hB T (f i) s ω) T n := by
    exact Finset.sum_comm
  filter_upwards [hX, hXc, ae_all_iff.mpr hAc, ae_all_iff.mpr hAv, h1, h2, h3]
    with ω hXω hXcω hAcω hAvω h1ω h2ω h3ω
  have hI : Tendsto
      (fun n ↦ finiteFirstSum F (fun s ↦ X s ω) (fun s i ↦ rowCont hB T (f i) s ω) T (ν n))
      atTop (𝓝 (finiteStochasticTerm hB T hF hp hC f ω)) := by
    convert h1ω.comp (hn₂.tendsto_atTop.comp hn₃.tendsto_atTop) using 1
    funext n
    exact (hMsumeq _ ω).symm
  have hWω : Tendsto (fun n ↦ finiteSecondSum F (fun s ↦ X s ω) T (ν n))
      atTop (𝓝 (finiteCovarianceTerm F T f X ω)) := by
    convert h2ω.comp hn₃.tendsto_atTop using 1
    funext n
    rfl
  have hQω : ∀ᶠ n in atTop, finiteSquareSum (fun s ↦ X s ω) T (ν n) ≤
      (∑ i, rowEnergyPath (f i) T ω) + 1 := by
    simpa only [Function.comp_apply, ν] using
      (h3ω.eventually_lt_const (lt_add_one _)).mono (fun _ h ↦ h.le)
  apply finiteIto_of_partition_limits hF T (c := c ω) (ν := ν)
    (fun s ↦ funext (hXω s)) hXcω.continuousOn hν
    ((finiteFirstSum_tendsto_stieltjes hF T (fun s ↦ X s ω) (fun s i ↦ A i s ω)
      hXcω.continuousOn hAcω hAvω).comp hν) hI hWω hQω

end
end MindFormal.GroupsWorld
