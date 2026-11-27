import MindFormal.Tools.GroupsWorld.StoppedVariation
import MindFormal.Tools.FiniteVariationQuadraticVariation
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Adding arbitrary continuous finite-variation paths preserves the actual
row bracket. Uniform partitions run through all positive mesh counts. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus

theorem tendstoInMeasure_nat_add_iff {Ω E : Type*} [MeasurableSpace Ω] [EDist E]
    {μ : Measure Ω} (f : ℕ → Ω → E) (g : Ω → E) (k : ℕ) :
    TendstoInMeasure μ (fun n ↦ f (n + k)) atTop g ↔ TendstoInMeasure μ f atTop g := by
  constructor
  · intro h ε hε
    exact (tendsto_add_atTop_iff_nat k).mp (h ε hε)
  · intro h ε hε
    exact (tendsto_add_atTop_iff_nat k).mpr (h ε hε)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_quadraticSum_tendsto (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (t : ℝ≥0) :
    TendstoInMeasure μ (BrownianFiltration.quadraticSum (rowCont hB T f) t)
      atTop (rowEnergyPath f t) := by
  have h : TendstoInMeasure μ
      (fun n ↦ quadraticVariationApprox (rowCont hB T f) t n) atTop (rowEnergyPath f t) :=
    (tendstoInMeasure_nat_add_iff (μ := μ)
      (fun n ↦ quadraticVariationApprox (rowCont hB T f) t n) (rowEnergyPath f t) 1).mp
        (rowCont_quadraticVariation hB T f t)
  apply h.congr_left
  intro n
  rw [quadraticVariationApprox_eq]

theorem rowCont_covariation_tendsto (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f g : OriginalRow ℱ μ T J) (t : ℝ≥0) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (rowCont hB T f) (rowCont hB T g) t n) atTop (rowCovPath f g t) :=
  (tendstoInMeasure_nat_add_iff _ _ 1).mp (rowCont_crossVariation hB T f g t)

theorem rowCont_add_bv_variation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (hA : ∀ s, Measurable (A s))
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Set.Icc 0 t))
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Set.Icc 0 t)) :
    HasQuadraticVariationInProbabilityAt (rowCont hB T f + A) μ t (rowEnergyPath f t) := by
  have h := tendstoInMeasure_qv_add_bv (μ := μ) (rowCont hB T f) A t
    (fun s ↦ ((rowCont_adapted hB T f s).measurable).mono (ℱ.le s) le_rfl)
    hA hc hv (rowCont_quadraticSum_tendsto hB T f t)
  have hq : TendstoInMeasure μ
      (fun n ↦ quadraticVariationApprox (rowCont hB T f + A) t n) atTop
        (rowEnergyPath f t) := by
    apply h.congr_left
    intro n
    rw [quadraticVariationApprox_eq]
  exact (tendstoInMeasure_nat_add_iff (μ := μ)
    (fun n ↦ quadraticVariationApprox (rowCont hB T f + A) t n) (rowEnergyPath f t) 1).mpr hq

end
end MindFormal.GroupsWorld
