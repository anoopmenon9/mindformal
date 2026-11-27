import MindFormal.Run.CountableScopeRepair.LocalRows
import MindFormal.Tools.CountableScopeRepair.Uniqueness
import MindFormal.Tools.GroupsWorld.StoppedFiniteVariation
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair.OriginalWindows
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

def bracket (H : ℝ≥0) (loading : ℝ≥0 × Ω → J → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 H, ∑' j, ‖loading (t, ω) j‖ₑ ^ 2 ∂MathFin.ItoIntegralL2.timeMeasure

namespace Window

def stop (w : Window hB H X loading) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    Window hB H (fun t ω ↦ X (stopTime (τ ω) t) ω)
      (fun z j ↦ (stopSet τ).indicator (fun z ↦ loading z j) z) where
  time := w.time
  time_le := w.time_le
  stopping := w.stopping
  row := restrictRow H (stopSet τ) (measurableSet_stopSet hτ) w.row
  row_native := by
    filter_upwards [w.row_native, ae_time_of_pred (ae_all_iff.mpr fun j ↦
      coeFn_indicatorCLM (stopSet τ) (measurableSet_stopSet hτ) (w.row j))]
      with ω hn hc
    filter_upwards [hn, hc] with t hn hc j
    refine (hc j).trans ?_
    by_cases hs : (t, ω) ∈ stopSet τ
    · rw [indicator_of_mem hs, indicator_of_mem hs, hn j]
    · simp only [indicator_of_notMem hs, ite_self]
  path_native := by
    filter_upwards [rowCont_stopSet hB H w.row hτ, w.path_native] with ω hs hp t ht
    rw [hs t]
    change rowCont hB H w.row (stopTime (τ ω) t) ω = _
    rw [hp _ ((stopTime_le _ _).trans ht), stopTime_min_right]

omit [Countable J] in
theorem full_identity (w : Window hB H X loading) : ∀ᵐ ω ∂μ, w.time ω = H →
    (∀ t ≤ H, rowCont hB H w.row t ω = X t ω) ∧
      sourceEnergy H w.row ω = bracket H loading ω := by
  filter_upwards [w.path_native, w.row_native] with ω hp hn hH
  refine ⟨fun t ht ↦ by simpa only [hH, min_eq_left ht] using hp t ht, ?_⟩
  apply lintegral_congr_ae
  filter_upwards [hn, ae_restrict_mem measurableSet_Ioc] with t hn ht
  apply tsum_congr
  intro j
  rw [hn j, hH, ite_eq_left ht.2]

theorem row_zero_of_loading (w : Window hB H X loading)
    (hl : ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, loading (t, ω) j = 0) : w.row = 0 := by
  have hz : ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, w.row j (t, ω) = 0 := by
    filter_upwards [w.row_native, hl] with ω hn hl
    filter_upwards [hn, hl] with t hn hl j
    rw [hn j]
    split_ifs <;> simp only [hl j]
  have hp := ae_pred_of_time (ℱ := ℱ) (H := H) (P := fun z ↦ ∀ j, w.row j z = 0) (by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ (Lp.stronglyMeasurable (w.row j)).measurableSet_eq_fun
      stronglyMeasurable_const) hz
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [hp, Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ H)] with z hz h0
  exact (hz j).trans h0.symm

theorem row_zero_of_variation (w : Window hB H X loading)
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ X t ω) (Icc 0 H)) : w.row = 0 := by
  apply row_zero_of_boundedVariation hB H w.row
  filter_upwards [w.path_native, hv] with ω hp hv
  have hs := boundedVariationOn_stopped X (fun ω ↦ (w.time ω : WithTop ℝ≥0)) H ω hv
  have he : EqOn (fun t ↦ rowCont hB H w.row t ω)
      (fun t ↦ stoppedProcess X (fun ω ↦ (w.time ω : WithTop ℝ≥0)) t ω) (Icc 0 H) := by
    intro t ht
    convert hp t ht.2 using 1
    congr 2
  unfold BoundedVariationOn
  rw [eVariationOn.congr he]
  exact hs

end Window

variable (w : ℕ → Window hB H X loading)
  (hcover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H)
include w hcover

theorem loading_zero_of_variation
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ X t ω) (Icc 0 H)) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, loading (t, ω) j = 0 := by
  have hz (k : ℕ) := (w k).row_zero_of_variation hv
  have hc (k : ℕ) : ∀ᵐ z ∂predMeasure ℱ μ H, ∀ j, (w k).row j z = 0 := by
    rw [hz k]
    exact ae_all_iff.mpr fun _ ↦ Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ H)
  filter_upwards [hcover, ae_all_iff.mpr fun k ↦ (w k).row_native,
    ae_all_iff.mpr fun k ↦ ae_time_of_pred (hc k)] with ω ⟨k, hk⟩ hn hc
  filter_upwards [hn k, hc k, ae_restrict_mem measurableSet_Ioc] with t hn hc ht j
  have hh := (hn j).symm.trans (hc j)
  simpa only [hk, ite_eq_left ht.2] using hh

theorem path_zero_of_loading
    (hl : ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, loading (t, ω) j = 0) : ∀ᵐ ω ∂μ, ∀ t ≤ H, X t ω = 0 := by
  have hz (k : ℕ) := (w k).row_zero_of_loading hl
  have hc (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t, rowCont hB H (w k).row t ω = 0 := by
    rw [hz k]
    exact rowCont_loading_zero hB H
  filter_upwards [hcover, ae_all_iff.mpr fun k ↦ (w k).path_native,
    ae_all_iff.mpr hc] with ω ⟨k, hk⟩ hn hc t ht
  simpa only [hk, min_eq_left ht] using (hn k t ht).symm.trans (hc k t)

theorem tail_le {b V : ℝ} (hV : 0 ≤ V) (hb : 0 < b) :
    μ.real {ω | (∃ t ≤ H, b ≤ |X t ω|) ∧ bracket H loading ω ≤ ENNReal.ofReal V}
      ≤ rowPrice b V := by
  let v := Window.cumulative w
  apply price_of_eventual _ (fun k ↦ {ω | (∃ t ≤ H, b ≤ |rowCont hB H (v k).row t ω|) ∧
    sourceEnergy H (v k).row ω ≤ ENNReal.ofReal V})
    (fun k ↦ row_bracket_tail_le hB H (v k).row hV hb)
  filter_upwards [Window.cumulative_exhausts w hcover,
    ae_all_iff.mpr fun k ↦ (v k).full_identity] with ω ⟨K, hK⟩ hi hA
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hp, hq⟩ := hi k (hK k hk)
  obtain ⟨⟨t, ht, hb⟩, hV⟩ := hA
  exact ⟨⟨t, ht, by rwa [hp t ht]⟩, by rwa [hq]⟩

theorem quadraticSum_bracket :
    TendstoInMeasure μ (BrownianFiltration.quadraticSum X H) atTop
      (fun ω ↦ (bracket H loading ω).toReal) := by
  let v := Window.cumulative w
  apply tendstoInMeasure_of_localizations _ _
    (fun k ↦ BrownianFiltration.quadraticSum (rowCont hB H (v k).row) H)
    (fun k ↦ rowEnergyPath (v k).row H) (fun k ↦ {ω | (v k).time ω = H})
  · intro k
    have hm := ℱ.le H _ ((v k).stopping.measurableSet_eq H)
    simpa only [WithTop.coe_inj] using hm
  · exact Window.cumulative_exhausts w hcover
  · intro k
    filter_upwards [(v k).full_identity, rowEnergyPath_terminal H (v k).row]
      with ω hi hq hH
    obtain ⟨hp, he⟩ := hi hH
    refine ⟨?_, by rw [hq, he]⟩
    intro n
    unfold BrownianFiltration.quadraticSum
    apply Finset.sum_congr rfl
    intro i hi
    rw [hp _ (unifPart_le_T (Finset.mem_range.mp hi)),
      hp _ (unifPart_le_T (Finset.mem_range.mp hi).le)]
  · intro k
    exact rowCont_quadraticSum_tendsto hB H (v k).row H

end
end MindFormal.CountableScopeRepair.OriginalWindows
