import Mathlib.Probability.Moments.Covariance
import MindFormal.Tools.FiniteVariationQuadraticVariation
import MindFormal.Tools.A699Shared.RowCovariance
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

theorem covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hx : X =ᵐ[μ] X') (hy : Y =ᵐ[μ] Y') :
    cov[X,Y; μ] = cov[X',Y'; μ] := by
  unfold covariance
  rw [integral_congr_ae hx, integral_congr_ae hy]
  apply integral_congr_ae
  filter_upwards [hx,hy] with ω hx hy
  rw [hx,hy]

/-- The matrix-entry identity needs second moments, never independence.
The two mixed terms are kept separately even when the matrix is not symmetric. -/
theorem covariance_drift_innovation {Ω K : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (I Ξ : K → Ω → ℝ)
    (hI : ∀ i, MemLp (I i) 2 μ) (hΞ : ∀ i, MemLp (Ξ i) 2 μ) (i j : K) :
    cov[I i + Ξ i, I j + Ξ j; μ] =
      cov[I i, I j; μ] + cov[Ξ i, Ξ j; μ] +
        cov[I i, Ξ j; μ] + cov[Ξ i, I j; μ] := by
  rw [covariance_add_left (hI i) (hΞ i) ((hI j).add (hΞ j)),
    covariance_add_right (hI i) (hI j) (hΞ j),
    covariance_add_right (hΞ i) (hI j) (hΞ j)]
  ring

/-- At the original stopped rows the innovation covariance is the expectation
of the full common-source bracket, including off-diagonal entries. -/
theorem covariance_with_original_rows {Ω K J : Type*} [mΩ : MeasurableSpace Ω]
    [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (H t : ℝ≥0)
    (I : K → Ω → ℝ) (f : K → GroupsWorld.OriginalRow ℱ μ H J)
    (hI : ∀ i, MemLp (I i) 2 μ) (i j : K) :
    cov[I i + GroupsWorld.rowCont hB H (f i) t,
        I j + GroupsWorld.rowCont hB H (f j) t; μ] =
      cov[I i, I j; μ] + (∫ ω, GroupsWorld.rowCovPath (f i) (f j) t ω ∂μ) +
        cov[I i, GroupsWorld.rowCont hB H (f j) t; μ] +
        cov[GroupsWorld.rowCont hB H (f i) t, I j; μ] := by
  rw [covariance_drift_innovation I (fun i ↦ GroupsWorld.rowCont hB H (f i) t)
    hI (fun i ↦ GroupsWorld.rowCont_memLp hB H t (f i)) i j,
    A699Shared.rowCont_covariance]

end
end MindFormal.CompanionFoundations
