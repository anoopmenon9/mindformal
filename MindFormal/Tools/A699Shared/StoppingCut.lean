import MindFormal.Tools.GroupsWorld.RowStopping
import MindFormal.Tools.GroupsWorld.RowCutMaximal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld ItoFiltration
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The literal original predictable row after a stopping cut. This is
an L² row on the original filtration; its coefficient is zero through the
cut and unchanged afterward. No replacement innovation is introduced. -/
def afterOriginalRow (T : ℝ≥0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (f : OriginalRow ℱ μ T J) : OriginalRow ℱ μ T J :=
  f - restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f

theorem afterOriginalRow_coeff (T : ℝ≥0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (f : OriginalRow ℱ μ T J) (j : J) :
    ⇑(afterOriginalRow T hτ f j) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ if τ z.2 < (z.1 : WithTop ℝ≥0) then f j z else 0 := by
  change ⇑(f j - restrictPred (stopSet τ) (measurableSet_stopSet hτ) (f j)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub (f j) (restrictPred (stopSet τ) (measurableSet_stopSet hτ) (f j)),
    coeFn_indicatorCLM (stopSet τ) (measurableSet_stopSet hτ) (f j)] with z hs hc
  rw [hs, Pi.sub_apply, hc]
  by_cases ht : (z.1 : WithTop ℝ≥0) ≤ τ z.2
  · rw [indicator_of_mem (show z ∈ stopSet τ from ht)]
    simp only [not_lt.mpr ht, ite_false, sub_self]
  · rw [indicator_of_notMem (show z ∉ stopSet τ from ht)]
    simp only [lt_of_not_ge ht, ite_true, sub_zero]

/-- The post-cut original stochastic integral equals the actual process
increment, simultaneously at every elapsed time. The proof uses the
installed stopping theorem on original predictable rows and linearity;
it is not a time shift inferred from continuous path notation. Bounded
native localizations can therefore reuse one common probability-one set.
The formula is valid for every finite stopping time, even without a global
deterministic bound; later consumers retain their localization windows. -/
theorem rowCont_after_stop [Countable J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : OriginalRow ℱ μ T J)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      rowCont hB T (afterOriginalRow T hτ f) (τ ω + t) ω =
        rowCont hB T f (τ ω + t) ω - rowCont hB T f (τ ω) ω := by
  filter_upwards [rowCont_sub hB T f
    (restrictRow T (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ) f),
    rowCont_stopSet hB T f hτ] with ω hsub hstop t
  rw [afterOriginalRow, ← hsub, hstop]
  congr 1
  change rowCont hB T f (min ((τ ω + t : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω = _
  rw [min_eq_right (WithTop.coe_le_coe.mpr (show τ ω ≤ τ ω + t from le_self_add))]
  rfl

end
end MindFormal.A699Shared
