import MindFormal.Chapters.CountableScopeRepair.Constancy
import MindFormal.Run.CountableScopeRepair.StoppedProjection
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld Transactions
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

theorem stopped_const_loading_zero (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, mindFloor c = true → a c = 0) (H : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    (hconst : ∀ᵐ ω ∂E.ground.μ, ∀ t ∈ Icc (0 : ℝ) (stopTime (τ ω) H),
      linearValue (E.supportHistory ω) a t = linearValue (E.supportHistory ω) a 0) :
    ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0 := by
  have := E.ground.probability
  have hz (k : ℕ) : stoppedCombined E a H k τ hτ = 0 := by
    apply row_zero_of_boundedVariation E.brownian
    filter_upwards [hconst, stoppedCombined_path E a H k τ hτ] with ω hc hp
    let G := E.supportHistory ω
    let v : ℝ≥0 → ℝ := fun t ↦ linearDrift G a t
    let u : ℝ≥0 → ℝ≥0 := fun t ↦ min (stopTime (τ ω) t) (E.localTime H k ω)
    have hi := OwnNoiseToolkit.integrableOn_nnreal_of_intervalIntegrable H
      (linearDrift G a) (linear_drift_integrable G a (le_refl 0) H.coe_nonneg)
    have hv := timePrimitive_boundedVariation H v hi
    have hstop : BoundedVariationOn (fun t ↦ timePrimitive H v (u t)) (Icc 0 H) := by
      exact ne_top_of_le_ne_top hv
        (eVariationOn.comp_le_of_monotoneOn (timePrimitive H v) u
          (((monotone_stopTime (τ ω)).min monotone_const).monotoneOn _)
          (fun t ht ↦ ⟨bot_le, ((min_le_left _ _).trans (stopTime_le _ _)).trans ht.2⟩))
    have he : EqOn (fun t ↦ rowCont E.brownian H (stoppedCombined E a H k τ hτ) t ω)
        (fun t ↦ -timePrimitive H v (u t)) (Icc 0 H) := by
      intro t ht
      change rowCont E.brownian H (stoppedCombined E a H k τ hτ) t ω =
        -timePrimitive H v (u t)
      have hut : u t ≤ stopTime (τ ω) H :=
        (min_le_left _ _).trans (monotone_stopTime _ ht.2)
      have hu : u t ≤ H := hut.trans (stopTime_le _ _)
      have hacc := linear_accounting G a ha (le_refl 0) (u t).coe_nonneg
      simp only [Real.toNNReal_coe, Real.toNNReal_zero, G.driver_zero,
        Pi.zero_apply, sub_zero] at hacc
      rw [hc (u t) ⟨(u t).coe_nonneg, hut⟩, sub_self] at hacc
      rw [hp t ht.2, timePrimitive_eq_interval H v hu]
      have heq : (∫ x in (0 : ℝ)..(u t : ℝ), v x.toNNReal) =
          ∫ x in (0 : ℝ)..(u t : ℝ), linearDrift G a x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (u t).coe_nonneg] at hx
        simp only [v, Real.coe_toNNReal _ hx.1]
      rw [heq]
      change (∑ c, a c * G.driver (u t) c) = _
      linarith
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    simpa only [BoundedVariationOn, eVariationOn, edist_neg_neg] using hstop
  have hcoeff (k : ℕ) : ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ H,
      ∀ j, stoppedCombined E a H k τ hτ j z = 0 := by
    filter_upwards [ae_all_iff.mpr fun (_ : J) ↦ Lp.coeFn_zero ℝ 2
      (predMeasure E.ground.filtration E.ground.μ H)] with z hz' j
    simpa only [hz k, lp.coeFn_zero, Pi.zero_apply] using hz' j
  filter_upwards [E.localTime_exhausts H,
    ae_all_iff.mpr fun k ↦ ae_time_of_pred (stoppedCombined_loading E a H k τ hτ),
    ae_all_iff.mpr fun k ↦ ae_time_of_pred (hcoeff k)] with ω ⟨K, hK⟩ hc hz'
  filter_upwards [hc K, hz' K, ae_restrict_mem measurableSet_Ioc] with t hc hz' ht htτ j
  have he := hc j
  rw [hK K le_rfl, ite_eq_left ⟨htτ, ht.2⟩] at he
  exact he.symm.trans (hz' j)

theorem stopped_loading_driver_zero (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    (hl : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ stopTime (τ ω) H, linearNoise E a t ω = 0 := by
  have := E.ground.probability
  filter_upwards [E.localTime_exhausts H,
    ae_all_iff.mpr fun k ↦ stoppedCombined_path E a H k τ hτ,
    rowCont_loading_zero E.brownian H] with ω ⟨K, hK⟩ hp hz t ht
  have htH := ht.trans (stopTime_le _ _)
  have htτ : (t : WithTop ℝ≥0) ≤ τ ω :=
    (WithTop.coe_le_coe.mpr ht).trans (by rw [coe_stopTime]; exact min_le_right _ _)
  have he := hp K t htH
  rw [hK K le_rfl, stopTime_of_le htτ, min_eq_left htH,
    stoppedCombined_zero E a H K τ hτ hl] at he
  exact he.symm.trans (hz t)

/-- The exact iff on a bounded stopped interval, including zero horizon,
zero stop and an infinite stop. Initial values and every original row are retained. -/
theorem stopped_linear_const_iff (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, mindFloor c = true → a c = 0) (H : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ) :
    (∀ᵐ ω ∂E.ground.μ, ∀ t ∈ Icc (0 : ℝ) (stopTime (τ ω) H),
      linearValue (E.supportHistory ω) a t = linearValue (E.supportHistory ω) a 0) ↔
    (∀ᵐ ω ∂E.ground.μ,
      (∀ᵐ t, t ∈ Ioo (0 : ℝ) (stopTime (τ ω) H) →
        linearDrift (E.supportHistory ω) a t = 0) ∧
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0) := by
  have hdriver (hl : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0) :
      ∀ᵐ ω ∂E.ground.μ, ∀ t ∈ Icc (0 : ℝ) (stopTime (τ ω) H),
        (∑ c, a c * ((E.supportHistory ω).driver t.toNNReal c -
          (E.supportHistory ω).driver 0 c)) = 0 := by
    filter_upwards [stopped_loading_driver_zero E a H τ hτ hl] with ω hd t ht
    simpa only [(E.supportHistory ω).driver_zero, Pi.zero_apply, sub_zero, linearNoise] using
      hd t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  constructor
  · intro hc
    have hl := stopped_const_loading_zero E a ha H τ hτ hc
    filter_upwards [hc, hdriver hl, hl] with ω hc hd hl
    refine ⟨?_, hl⟩
    refine ae_zero_of_integral_zero_from (stopTime (τ ω) H).coe_nonneg
      (linear_drift_integrable (E.supportHistory ω) a (le_refl 0) (stopTime (τ ω) H).coe_nonneg) ?_
    intro t ht
    have h := linear_accounting (E.supportHistory ω) a ha (le_refl 0) ht.1
    rw [Real.toNNReal_zero, hd t ht, hc t ht] at h
    linarith
  · intro hh
    have hl := hh.mono fun _ h ↦ h.2
    filter_upwards [hh, hdriver hl] with ω hω hd t ht
    have h := linear_accounting (E.supportHistory ω) a ha (le_refl 0) ht.1
    rw [Real.toNNReal_zero, hd t ht, integral_zero_of_ae_zero ht hω.1] at h
    linarith

end
end MindFormal.CountableScopeRepair
