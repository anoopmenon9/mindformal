import MindFormal.Run.CountableScopeRepair.Innovation
import MindFormal.Tools.PredictableAgreement
set_option linter.style.header false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration GroupsWorld
open scoped NNReal ENNReal BigOperators

theorem ae_pred_of_time {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0} {P : ℝ≥0 × Ω → Prop}
    (hm : MeasurableSet[ℱ.predictable] {z | P z})
    (h : ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H), P (t, ω)) :
    ∀ᵐ z ∂predMeasure ℱ μ H, P z := by
  have hc : MeasurableSet[ℱ.predictable] {z | ¬ P z} := hm.compl
  rw [ae_iff, predMeasure, trim_measurableSet_eq ℱ.predictable_le_prod hc,
    Measure.prod_apply_symm (ℱ.predictable_le_prod _ hc)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with ω hω
  exact ae_iff.mp hω

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

def localCombined (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (k : ℕ) :=
  projectedRow H a (E.localRow H k)

theorem localCombined_path (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (k : ℕ) :
    letI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ H,
      rowCont E.brownian H (localCombined E a H k) t ω =
        linearNoise E a (min t (E.localTime H k ω)) ω := by
  have := E.ground.probability
  filter_upwards [rowCont_projected E.brownian H a (E.localRow H k), E.driver_native H k]
    with ω hp hd t ht
  exact (hp t).trans (Finset.sum_congr rfl fun c _ ↦ congrArg (a c * ·) (hd t ht c).symm)

theorem localCombined_loading (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (k : ℕ) :
    ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ H, ∀ j,
      localCombined E a H k j z = if z.1 ≤ E.localTime H k z.2 then
        ∑ c, a c * E.ownLoading z.2 z.1 c j else 0 := by
  have := E.ground.probability
  filter_upwards [projectedRow_coe H a (E.localRow H k), E.localRow_native H k]
    with z hp hn j
  calc
    _ = ∑ c, a c * E.localRow H k c j z := hp j
    _ = _ := ?_
  by_cases ht : z.1 ≤ E.localTime H k z.2
  · simp only [hn, ht, ite_true, NativeHistory.ownLoading]
  · simp only [hn, ht, ite_false, mul_zero, Finset.sum_const_zero]

theorem localCombined_zero (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (k : ℕ)
    (hl : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0) :
    localCombined E a H k = 0 := by
  have := E.ground.probability
  have hz : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, localCombined E a H k j (t, ω) = 0 := by
    filter_upwards [ae_time_of_pred (localCombined_loading E a H k), hl] with ω hc hl
    filter_upwards [hc, hl] with t hc hl j
    rw [hc j]
    split_ifs <;> simp only [hl j]
  have hp := ae_pred_of_time (ℱ := E.ground.filtration) (H := H)
    (P := fun z ↦ ∀ j, localCombined E a H k j z = 0) (by
    let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      (Lp.stronglyMeasurable (localCombined E a H k j)).measurableSet_eq_fun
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
