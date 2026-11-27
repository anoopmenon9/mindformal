import MindFormal.Tools.GroupsWorld.RectangleCovariance
import MindFormal.Tools.GroupsWorld.FiniteBlockVariation
set_option linter.style.header false

/-! The original continuous integral of every elementary loading row has
the actual integrated loading energy as its partition limit. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_finsetSum (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    {K : Type*} (S : Finset K) (f : K → OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (∑ i ∈ S, f i) t ω = ∑ i ∈ S, rowCont hB T (f i) t ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using rowCont_loading_zero hB T
  | @insert i S hi ih =>
      have ha := rowCont_add hB T (f i) (∑ j ∈ S, f j)
      filter_upwards [ha, ih] with ω haω hiω t
      simpa only [Finset.sum_insert hi, hiω t] using haω t

def elementaryProcess {T : ℝ≥0} (B : J → ℝ≥0 → Ω → ℝ)
    (c : RowRectangle ℱ T J →₀ ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ R ∈ c.support, (c R * R.event.indicator (fun _ ↦ (1 : ℝ)) ω) *
    (B R.source (min t R.right) ω - B R.source (min t R.left) ω)

theorem rowCont_elementary_at (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0}
    (c : RowRectangle ℱ T J →₀ ℝ) (t : ℝ≥0) :
    rowCont hB T (elementaryRow T c) t =ᵐ[μ] elementaryProcess B c t := by
  rw [elementaryRow, Finsupp.linearCombination_apply, Finsupp.sum]
  have hs := rowCont_finsetSum hB T c.support (fun R ↦ c R • rectangleRow (μ := μ) R)
  have hm := c.support.eventually_all.mpr fun R _ ↦ rowCont_smul hB T (c R) (rectangleRow R)
  have hr := c.support.eventually_all.mpr fun R _ ↦ rowCont_rectangle_at hB R t
  filter_upwards [hs, hm, hr] with ω hsω hmω hrω
  rw [hsω t]
  apply Finset.sum_congr rfl
  intro R hR
  rw [hmω R hR t, hrω R hR]
  ring

variable [Countable J] [DecidableEq J]

theorem rowCovPath_scaled_rectangles {T : ℝ≥0} (c d : ℝ)
    (R Q : RowRectangle ℱ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath (c • rectangleRow (μ := μ) R) (d • rectangleRow Q) t ω =
      (c * R.event.indicator (fun _ ↦ (1 : ℝ)) ω) *
        (d * Q.event.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (if R.source = Q.source then
            clippedIntervalCross R.left R.right Q.left Q.right t else 0) := by
  have hl := rowCovPath_smul_left c (rectangleRow (μ := μ) R) (d • rectangleRow Q)
  have hr := rowCovPath_smul_right d (rectangleRow (μ := μ) R) (rectangleRow Q)
  filter_upwards [hl, hr, rowCovPath_rectangle (μ := μ) R Q] with ω hlω hrω hω t
  rw [hlω t, hrω t, hω t]
  ring

theorem rowEnergyPath_elementary {T : ℝ≥0} (c : RowRectangle ℱ T J →₀ ℝ) :
    ∀ᵐ ω ∂μ, ∀ t, rowEnergyPath (elementaryRow (μ := μ) T c) t ω =
      ∑ R ∈ c.support, ∑ Q ∈ c.support,
        (c R * R.event.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (c Q * Q.event.indicator (fun _ ↦ (1 : ℝ)) ω) *
            (if R.source = Q.source then
              clippedIntervalCross R.left R.right Q.left Q.right t else 0) := by
  let f : RowRectangle ℱ T J → OriginalRow ℱ μ T J := fun R ↦ c R • rectangleRow R
  have he : elementaryRow (μ := μ) T c = ∑ R ∈ c.support, f R := by
    rw [elementaryRow, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← rowCovPath_self, he]
  have hl := rowCovPath_sum_left c.support f (∑ R ∈ c.support, f R)
  have hr := c.support.eventually_all.mpr fun R _ ↦ rowCovPath_sum_right c.support (f R) f
  have hp := c.support.eventually_all.mpr fun R _ ↦ c.support.eventually_all.mpr
    fun Q _ ↦ rowCovPath_scaled_rectangles (μ := μ) (c R) (c Q) R Q
  filter_upwards [hl, hr, hp] with ω hlω hrω hpω t
  rw [hlω t]
  apply Finset.sum_congr rfl
  intro R hR
  rw [hrω R hR t]
  apply Finset.sum_congr rfl
  intro Q hQ
  exact hpω R hR Q hQ t

omit [DecidableEq J] in
theorem rowCont_elementary_variation (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0}
    (c : RowRectangle ℱ T J →₀ ℝ) (t : ℝ≥0) :
    HasQuadraticVariationInProbabilityAt (rowCont hB T (elementaryRow (μ := μ) T c)) μ t
      (rowEnergyPath (elementaryRow (μ := μ) T c) t) := by
  classical
  have hm (R : RowRectangle ℱ T J) (_ : R ∈ c.support) :
      AEStronglyMeasurable (fun ω ↦ c R * R.event.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (measurable_const.mul (measurable_const.indicator
      ((ℱ.le R.left) R.event R.known))).aestronglyMeasurable
  have h := finite_source_blocks_variation hB c.support RowRectangle.source
    RowRectangle.left RowRectangle.right
      (fun R ω ↦ c R * R.event.indicator (fun _ ↦ (1 : ℝ)) ω) hm t
  apply h.congr
  · intro s
    exact (rowCont_elementary_at hB c s).symm
  · exact (rowEnergyPath_elementary c).mono fun ω hω ↦ (hω t).symm

end
end MindFormal.GroupsWorld
