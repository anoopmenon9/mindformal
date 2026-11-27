import MindFormal.Run.CountableScopeRepair.Projected
import MindFormal.Tools.CountableScopeRepair.Uniqueness
import MindFormal.Tools.GroupsWorld.StoppedFiniteVariation
import MindFormal.Chapters.Ch15.LinearContrast
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld Transactions
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

/-- No moment of the drift variation is used in the original-source uniqueness step. -/
theorem linear_const_loading_zero (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, mindFloor c = true → a c = 0) (H : ℝ≥0)
    (hconst : ∀ᵐ ω ∂E.ground.μ, ∀ t ∈ Icc (0 : ℝ) H,
      linearValue (E.supportHistory ω) a t = linearValue (E.supportHistory ω) a 0) :
    ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0 := by
  have := E.ground.probability
  have hz (k : ℕ) : localCombined E a H k = 0 := by
    apply row_zero_of_boundedVariation E.brownian
    filter_upwards [hconst, localCombined_path E a H k] with ω hc hp
    let G := E.supportHistory ω
    let v : ℝ≥0 → ℝ := fun t ↦ linearDrift G a t
    have hi := OwnNoiseToolkit.integrableOn_nnreal_of_intervalIntegrable H
      (linearDrift G a) (linear_drift_integrable G a (le_refl 0) H.coe_nonneg)
    have hv := timePrimitive_boundedVariation H v hi
    have hstop : BoundedVariationOn (fun t ↦ timePrimitive H v (min t (E.localTime H k ω)))
        (Icc 0 H) := by
      exact ne_top_of_le_ne_top hv
        (eVariationOn.comp_le_of_monotoneOn (timePrimitive H v)
          (fun t ↦ min t (E.localTime H k ω)) ((monotone_id.min monotone_const).monotoneOn _)
          (fun t ht ↦ ⟨bot_le, (min_le_left _ _).trans ht.2⟩))
    have he : EqOn (fun t ↦ rowCont E.brownian H (localCombined E a H k) t ω)
        (fun t ↦ -timePrimitive H v (min t (E.localTime H k ω))) (Icc 0 H) := by
      intro t ht
      change rowCont E.brownian H (localCombined E a H k) t ω =
        -timePrimitive H v (min t (E.localTime H k ω))
      let u := min t (E.localTime H k ω)
      have hu : u ≤ H := (min_le_left _ _).trans ht.2
      have hacc := linear_accounting G a ha (le_refl 0) u.coe_nonneg
      have hzero : G.driver 0 = 0 := G.driver_zero
      simp only [Real.toNNReal_coe, Real.toNNReal_zero, hzero, Pi.zero_apply, sub_zero] at hacc
      have hval := hc u ⟨u.coe_nonneg, hu⟩
      rw [hval, sub_self] at hacc
      rw [hp t ht.2, timePrimitive_eq_interval H v hu]
      have heq : (∫ x in (0 : ℝ)..(u : ℝ), v x.toNNReal) =
          ∫ x in (0 : ℝ)..(u : ℝ), linearDrift G a x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le u.coe_nonneg] at hx
        simp only [v, Real.coe_toNNReal _ hx.1]
      rw [heq]
      change (∑ c, a c * G.driver u c) = _
      linarith
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    simpa only [BoundedVariationOn, eVariationOn, edist_neg_neg] using hstop
  have hcoeff (k : ℕ) : ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ H,
      ∀ j, localCombined E a H k j z = 0 := by
    filter_upwards [ae_all_iff.mpr fun (_ : J) ↦ Lp.coeFn_zero ℝ 2
      (predMeasure E.ground.filtration E.ground.μ H)] with z hz' j
    simpa only [hz k, lp.coeFn_zero, Pi.zero_apply] using hz' j
  filter_upwards [E.localTime_exhausts H,
    ae_all_iff.mpr fun k ↦ ae_time_of_pred (localCombined_loading E a H k),
    ae_all_iff.mpr fun k ↦ ae_time_of_pred (hcoeff k)] with ω ⟨K, hK⟩ hc hz'
  filter_upwards [hc K, hz' K, ae_restrict_mem measurableSet_Ioc] with t hc hz' ht j
  have he := hc j
  rw [hK K le_rfl, ite_eq_left ht.2] at he
  exact he.symm.trans (hz' j)

theorem linear_loading_driver_zero (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0)
    (hl : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ H, linearNoise E a t ω = 0 := by
  have := E.ground.probability
  have hzero := rowCont_loading_zero E.brownian H
  have hpath (k : ℕ) := localCombined_path E a H k
  filter_upwards [E.localTime_exhausts H, ae_all_iff.mpr hpath, hzero]
    with ω ⟨K, hK⟩ hp hz t ht
  have he := hp K t ht
  rw [hK K le_rfl, min_eq_left ht, localCombined_zero E a H K hl] at he
  exact he.symm.trans (hz t)

/-- Full native finite linear contrasts, with every original source retained. -/
theorem linear_const_iff (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, mindFloor c = true → a c = 0) (H : ℝ≥0) :
    (∀ᵐ ω ∂E.ground.μ, ∀ t ∈ Icc (0 : ℝ) H,
      linearValue (E.supportHistory ω) a t = linearValue (E.supportHistory ω) a 0) ↔
    (∀ᵐ ω ∂E.ground.μ,
      (∀ᵐ t, t ∈ Ioo (0 : ℝ) H → linearDrift (E.supportHistory ω) a t = 0) ∧
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0) := by
  have hdriver (hl : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, (∑ c, a c * E.ownLoading ω t c j) = 0) :
      ∀ᵐ ω ∂E.ground.μ, ∀ t ∈ Icc (0 : ℝ) H,
        (∑ c, a c * ((E.supportHistory ω).driver t.toNNReal c -
          (E.supportHistory ω).driver 0 c)) = 0 := by
    filter_upwards [linear_loading_driver_zero E a H hl] with ω hd t ht
    simpa only [(E.supportHistory ω).driver_zero, Pi.zero_apply, sub_zero, linearNoise] using
      hd t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  constructor
  · intro hc
    have hl := linear_const_loading_zero E a ha H hc
    filter_upwards [hc, hdriver hl, hl] with ω hc hd hl
    refine ⟨?_, hl⟩
    refine ae_zero_of_integral_zero_from H.coe_nonneg
      (linear_drift_integrable (E.supportHistory ω) a (le_refl 0) H.coe_nonneg) ?_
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
