import MindFormal.Tools.ConstantIntegral
import MindFormal.Tools.GroupsWorld.RowLinearity
import MindFormal.Tools.GroupsWorld.RowStopping
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The finite original-source row with prescribed constant coefficients.
It lives in the same predictable integral space as a complete native run. -/
def constantOriginalRow (T : ℝ≥0) (a : J → ℝ) : OriginalRow ℱ μ T J :=
  ⟨fun j ↦ constRow T (a j), @Memℓp.all J (fun _ ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    2 (fun _ ↦ inferInstance) inferInstance _⟩

/-- A constant original row integrates to its actual source increments on
one event valid at every time, including degenerate and zero rows. -/
theorem constantOriginalRow_integral (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (a : J → ℝ) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (constantOriginalRow T a) t ω =
      ∑ j, a j * (B j (min t T) ω - B j 0 ω) := by
  filter_upwards [rowCont_finite hB T (constantOriginalRow T a),
    itoVecCont_constRow hB T a] with ω hf hc t
  exact (hf t).trans (hc t)

/-- Takes an original predictable row whose coefficients equal a constant
row up to an actual stopping time and vanish afterwards. Provides the
stopped original Brownian linear combination, simultaneously in time.
Consumers establish the coefficient equality from their native amplitude;
no Gaussian law or stochastic-integral identity is assumed. -/
theorem stopped_constant_row (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (a : J → ℝ) (f : OriginalRow ℱ μ T J)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hf : ∀ j, ∀ᵐ z ∂predMeasure ℱ μ T,
      f j z = if z.1 ≤ τ z.2 then a j else 0) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T f t ω =
      ∑ j, a j * (B j (min (min t (τ ω)) T) ω - B j 0 ω) := by
  let S := stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))
  have hS : MeasurableSet[ℱ.predictable] S := measurableSet_stopSet hτ
  have he : f = restrictRow T S hS (constantOriginalRow T a) := by
    apply Subtype.ext
    funext j
    apply Lp.ext
    filter_upwards [hf j,
      ((Lp.memLp (constRow (ℱ := ℱ) (μ := μ) T (a j))).indicator hS).coeFn_toLp,
      coeFn_constRow (ℱ := ℱ) (μ := μ) T (a j)] with z hz hr hc
    change f j z = (((Lp.memLp (constRow T (a j))).indicator hS).toLp _) z
    rw [hz, hr]
    by_cases hs : z.1 ≤ τ z.2
    · rw [ite_eq_left hs, indicator_of_mem (show z ∈ S from WithTop.coe_le_coe.mpr hs), hc]
    · rw [ite_eq_right hs, indicator_of_notMem (show z ∉ S from
        fun hh ↦ hs (WithTop.coe_le_coe.mp hh))]
  rw [he]
  filter_upwards [rowCont_stopSet hB T (constantOriginalRow T a) hτ,
    constantOriginalRow_integral hB T a] with ω hs hc t
  rw [hs t]
  change rowCont hB T (constantOriginalRow T a)
    (min (t : WithTop ℝ≥0) (τ ω)).untopA ω = _
  rw [← WithTop.coe_min]
  exact hc (min t (τ ω))

end
end MindFormal.A699Shared
