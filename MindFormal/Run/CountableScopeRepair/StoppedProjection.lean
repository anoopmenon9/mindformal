import MindFormal.Run.CountableScopeRepair.Projected
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration GroupsWorld
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

theorem monotone_stopTime (r : WithTop ℝ≥0) : Monotone (stopTime r) := by
  intro s t hst
  apply WithTop.coe_le_coe.mp
  rw [coe_stopTime, coe_stopTime]
  exact min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl

theorem stopTime_min_right (r : WithTop ℝ≥0) (s t : ℝ≥0) :
    stopTime r (min s t) = min (stopTime r s) t := by
  apply WithTop.coe_injective
  simp only [coe_stopTime, WithTop.coe_min]
  ac_rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

def stoppedCombined (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (k : ℕ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ) :=
  restrictRow H (stopSet τ) (measurableSet_stopSet hτ) (localCombined E a H k)

theorem stoppedCombined_path (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (k : ℕ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ) :
    letI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ H,
      rowCont E.brownian H (stoppedCombined E a H k τ hτ) t ω =
        linearNoise E a (min (stopTime (τ ω) t) (E.localTime H k ω)) ω := by
  have := E.ground.probability
  filter_upwards [rowCont_stopSet E.brownian H (localCombined E a H k) hτ,
    localCombined_path E a H k] with ω hs hp t ht
  exact (hs t).trans (hp (stopTime (τ ω) t) ((stopTime_le _ _).trans ht))

theorem stoppedCombined_loading (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (k : ℕ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ) :
    ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ H, ∀ j,
      stoppedCombined E a H k τ hτ j z =
        if z ∈ stopSet τ ∧ z.1 ≤ E.localTime H k z.2 then
          ∑ c, a c * E.ownLoading z.2 z.1 c j else 0 := by
  have := E.ground.probability
  filter_upwards [localCombined_loading E a H k,
    ae_all_iff.mpr fun j ↦ coeFn_indicatorCLM (stopSet τ) (measurableSet_stopSet hτ)
      (localCombined E a H k j)] with z hc hi j
  change restrictPred (stopSet τ) (measurableSet_stopSet hτ) (localCombined E a H k j) z = _
  rw [hi j]
  by_cases hs : z ∈ stopSet τ
  · rw [indicator_of_mem hs]
    exact (hc j).trans (by simp only [hs, true_and]; rfl)
  · simp only [indicator_of_notMem hs, hs, false_and, ite_false]

theorem stoppedCombined_zero (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (k : ℕ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    (hl : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0) :
    stoppedCombined E a H k τ hτ = 0 := by
  have := E.ground.probability
  have hz : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, stoppedCombined E a H k τ hτ j (t, ω) = 0 := by
    filter_upwards [ae_time_of_pred (stoppedCombined_loading E a H k τ hτ), hl] with ω hc hl
    filter_upwards [hc, hl] with t hc hl j
    rw [hc j]
    split_ifs with ht
    · exact hl ht.1 j
    · rfl
  have hp := ae_pred_of_time (ℱ := E.ground.filtration) (H := H)
    (P := fun z ↦ ∀ j, stoppedCombined E a H k τ hτ j z = 0) (by
    let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      (Lp.stronglyMeasurable (stoppedCombined E a H k τ hτ j)).measurableSet_eq_fun
        stronglyMeasurable_const) hz
  apply Subtype.ext
  apply funext
  intro j
  apply Lp.ext
  filter_upwards [hp, Lp.coeFn_zero ℝ 2 (predMeasure E.ground.filtration E.ground.μ H)]
    with z hz hz0
  exact (hz j).trans hz0.symm

end
end MindFormal.CountableScopeRepair
