import MindFormal.Run.CountableScopeRepair.Brackets
import MindFormal.Run.CountableScopeRepair.StoppedProjection
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair.OriginalWindows
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

/-- One original equation window for a scalar innovation. No tail, bracket,
constancy, nesting or global square-integrability conclusion is a field. -/
structure Window (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) (loading : ℝ≥0 × Ω → J → ℝ) where
  time : Ω → ℝ≥0
  time_le : ∀ ω, time ω ≤ H
  stopping : IsStoppingTime ℱ (fun ω ↦ (time ω : WithTop ℝ≥0))
  row : OriginalRow ℱ μ H J
  row_native : ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
    ∀ j, row j (t, ω) = if t ≤ time ω then loading (t, ω) j else 0
  path_native : ∀ᵐ ω ∂μ, ∀ t ≤ H,
    rowCont hB H row t ω = X (min t (time ω)) ω

namespace Window

/-- Pasting adds only the portion of the second window beyond the first.
It gives the maximum stopping time without selecting a future-dependent row. -/
def join (v w : Window hB H X loading) : Window hB H X loading where
  time ω := max (v.time ω) (w.time ω)
  time_le ω := max_le (v.time_le ω) (w.time_le ω)
  stopping := by simpa only [WithTop.coe_max] using v.stopping.max w.stopping
  row := v.row + (w.row - restrictRow H (stopSet (fun ω ↦ (v.time ω : WithTop ℝ≥0)))
    (measurableSet_stopSet v.stopping) w.row)
  row_native := by
    have hc := ae_time_of_pred (ae_all_iff.mpr fun j ↦
      coeFn_indicatorCLM (stopSet (fun ω ↦ (v.time ω : WithTop ℝ≥0)))
        (measurableSet_stopSet v.stopping) (w.row j))
    have ha := ae_time_of_pred (ae_all_iff.mpr fun j ↦ Lp.coeFn_add (v.row j)
      ((w.row - restrictRow H (stopSet (fun ω ↦ (v.time ω : WithTop ℝ≥0)))
        (measurableSet_stopSet v.stopping) w.row) j))
    have hs := ae_time_of_pred (ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (w.row j)
      (restrictRow H (stopSet (fun ω ↦ (v.time ω : WithTop ℝ≥0)))
        (measurableSet_stopSet v.stopping) w.row j))
    filter_upwards [v.row_native, w.row_native, hc, ha, hs] with ω hv hw hc ha hs
    filter_upwards [hv, hw, hc, ha, hs] with t hv hw hc ha hs j
    refine (ha j).trans ((congrArg (v.row j (t, ω) + ·) (hs j)).trans ?_)
    change v.row j (t, ω) + (w.row j (t, ω) - restrictPred _ _ (w.row j) (t, ω)) = _
    rw [hc j, hv j, hw j]
    have hmem : (t, ω) ∈ stopSet (fun ω ↦ (v.time ω : WithTop ℝ≥0)) ↔ t ≤ v.time ω :=
      WithTop.coe_le_coe
    by_cases ht : t ≤ v.time ω
    · rw [indicator_of_mem (hmem.mpr ht), hw j]
      by_cases hu : t ≤ w.time ω <;> simp [ht, hu, le_max_iff]
    · rw [indicator_of_notMem (hmem.not.mpr ht)]
      by_cases hu : t ≤ w.time ω <;> simp [ht, hu, le_max_iff]
  path_native := by
    let cut := restrictRow H (stopSet (fun ω ↦ (v.time ω : WithTop ℝ≥0)))
      (measurableSet_stopSet v.stopping) w.row
    filter_upwards [v.path_native, w.path_native,
      rowCont_add hB H v.row (w.row - cut), rowCont_sub hB H w.row cut,
      rowCont_stopSet hB H w.row v.stopping] with ω hv hw ha hs hc t ht
    change rowCont hB H (v.row + (w.row - cut)) t ω = _
    rw [ha t, ← hs t, hc t]
    change rowCont hB H v.row t ω + (rowCont hB H w.row t ω -
      rowCont hB H w.row (stopTime (v.time ω) t) ω) = _
    have hstop : stopTime (v.time ω) t = min t (v.time ω) := by
      apply WithTop.coe_injective
      simp only [coe_stopTime, WithTop.coe_min]
    rw [hstop, hv t ht, hw t ht, hw _ ((min_le_left _ _).trans ht)]
    rcases le_total (v.time ω) (w.time ω) with h | h
    · rw [max_eq_right h, min_assoc, min_eq_left h]
      ring
    · rw [max_eq_left h, min_assoc, min_eq_right h]
      ring

def cumulative (w : ℕ → Window hB H X loading) : ℕ → Window hB H X loading
  | 0 => w 0
  | k + 1 => (cumulative w k).join (w (k + 1))

theorem cumulative_time_mono (w : ℕ → Window hB H X loading) (ω : Ω) :
    Monotone (fun k ↦ (cumulative w k).time ω) := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_max_left _ _

theorem le_cumulative_time (w : ℕ → Window hB H X loading) (k : ℕ) (ω : Ω) :
    (w k).time ω ≤ (cumulative w k).time ω := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

theorem cumulative_exhausts (w : ℕ → Window hB H X loading)
    (h : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) :
    ∀ᵐ ω ∂μ, ∃ K, ∀ k ≥ K, (cumulative w k).time ω = H := by
  filter_upwards [h] with ω ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ le_antisymm ((cumulative w k).time_le ω) ?_⟩
  exact hK.symm.trans_le
    ((le_cumulative_time w K ω).trans (cumulative_time_mono w ω hk))

end Window
end
end MindFormal.CountableScopeRepair.OriginalWindows
