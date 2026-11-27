import MindFormal.Run.CountableScopeRepair.Innovation
import MindFormal.Tools.CountableScopeRepair.LocalConvergence
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld StochasticCalculus
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open scoped NNReal ENNReal Topology BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

theorem rowEnergyPath_terminal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} (H : ℝ≥0) (f : OriginalRow ℱ μ H J) :
    ∀ᵐ ω ∂μ, rowEnergyPath f H ω = (sourceEnergy H f ω).toReal := by
  have hm : Measurable[ℱ.predictable] (fun z ↦ ∑' j, ‖f j z‖ₑ ^ 2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Measurable.tsum fun j ↦ (Lp.stronglyMeasurable (f j)).measurable.enorm.pow_const 2
  have hm' := hm.mono ℱ.predictable_le_prod le_rfl
  filter_upwards [ae_time_of_pred (rowEnergyDensity_finite f)] with ω hfinite
  change (∫ t in Ioc 0 (min H H), rowEnergyDensity f (t, ω)
    ∂MathFin.ItoIntegralL2.timeMeasure) = _
  rw [min_self]
  exact integral_toReal
    ((hm'.comp (measurable_id.prodMk measurable_const)).aemeasurable) hfinite

/-- Quadratic sums of the actual stopped native innovation converge to the
complete combined-loading bracket. The localizations and the limit stay
on the original sample space and filtration. -/
theorem native_innovation_bracket (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0)
    (r : OriginalRow E.ground.filtration E.ground.μ H J)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ) :
    TendstoInMeasure E.ground.μ (BrownianFiltration.quadraticSum (innovation E a H r τ) H)
      atTop (fun ω ↦ (innovationBracket E a H r τ ω).toReal) := by
  have := E.ground.probability
  let cut := fun k ↦ restrictRow H (stopSet τ) (measurableSet_stopSet hτ)
    (projectedRow H a (E.localRow H k) - r)
  apply tendstoInMeasure_of_localizations _ _
    (fun k ↦ BrownianFiltration.quadraticSum (rowCont E.brownian H (cut k)) H)
    (fun k ↦ rowEnergyPath (cut k) H) (fun k ↦ {ω | E.localTime H k ω = H})
  · intro k
    have hm := E.ground.filtration.le H _
      ((E.localTime_stopping H k).measurableSet_eq H)
    simpa only [WithTop.coe_inj] using hm
  · exact E.localTime_exhausts H
  · intro k
    filter_upwards [native_innovation_local_identity E a H r τ hτ k,
      rowEnergyPath_terminal H (cut k)] with ω hi hq hH
    obtain ⟨hp, he⟩ := hi hH
    refine ⟨?_, by rw [hq, he]⟩
    intro n
    unfold BrownianFiltration.quadraticSum
    apply Finset.sum_congr rfl
    intro i hi
    rw [hp _ (unifPart_le_T (Finset.mem_range.mp hi)),
      hp _ (unifPart_le_T (Finset.mem_range.mp hi).le)]
  · intro k
    exact rowCont_quadraticSum_tendsto E.brownian H (cut k) H

/-- Closed positive-threshold excursions retain the exact zero-bracket price. -/
theorem native_innovation_tail_le (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0)
    (r : OriginalRow E.ground.filtration E.ground.μ H J)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    {b V : ℝ} (hV : 0 ≤ V) (hb : 0 < b) :
    E.ground.μ.real {ω | (∃ t ≤ H, b ≤ |innovation E a H r τ t ω|) ∧
      innovationBracket E a H r τ ω ≤ ENNReal.ofReal V} ≤ rowPrice b V := by
  have := E.ground.probability
  let cut := fun k ↦ restrictRow H (stopSet τ) (measurableSet_stopSet hτ)
    (projectedRow H a (E.localRow H k) - r)
  apply price_of_eventual _
    (fun k ↦ {ω | (∃ t ≤ H, b ≤ |rowCont E.brownian H (cut k) t ω|) ∧
      sourceEnergy H (cut k) ω ≤ ENNReal.ofReal V})
    (fun k ↦ row_bracket_tail_le E.brownian H (cut k) hV hb)
  filter_upwards [E.localTime_exhausts H,
    ae_all_iff.mpr (native_innovation_local_identity E a H r τ hτ)] with ω ⟨K, hK⟩ hi hA
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hp, hq⟩ := hi k (hK k hk)
  obtain ⟨⟨t, ht, hbig⟩, hV⟩ := hA
  exact ⟨⟨t, ht, by rwa [← hp t ht]⟩, by rwa [hq]⟩

end
end MindFormal.CountableScopeRepair
