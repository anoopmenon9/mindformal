import MindFormal.Run.CountableScopeRepair.Comparison
import MindFormal.Chapters.CountableScopeRepair.Definitions
import MindFormal.Chapters.Ch15.NativeTube
import MindFormal.Example.LeadConfidence.Coordinates
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair
noncomputable section
open LeadConfidence Set MeasureTheory ProbabilityTheory ItoFiltration GroupsWorld Transactions
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

omit [Fintype T] [Countable J] in
theorem contrast_sum [DecidableEq J] (fav riv : Fin N) (j : J) (υ : ℝ)
    (z : J → ℝ) (i : Fin N) :
    (∑' k, contrastLoading (n := n) (T := T) fav riv j υ (.inr i) k * z k) =
      (if i = fav then υ else if i = riv then -υ else 0) * z j := by
  simp [contrastLoading, ite_mul]

omit [Fintype T] [Countable J] in
theorem contrast_sum_writer [DecidableEq J] (fav riv : Fin N) (j : J) (υ : ℝ)
    (z : J → ℝ) (c : WriterIndex N n T) :
    (∑' k, contrastLoading fav riv j υ (.inl c) k * z k) = 0 := by
  simp [contrastLoading]

theorem first_native_stopping (E : NativeHistory Ω N n T Λ J) :
    IsStoppingTime E.ground.filtration (fun ω ↦ (E.supportHistory ω).hitTime false 0) :=
  physicalGlobal_hitTime_stopping E.supportHistory E.ground.filtration E.records_adapted false 0

theorem writerExit_stopping {D : Type*} [Fintype D] (E : NativeHistory Ω N n T Λ J)
    (coord : D → CoordinateIndex (Fin N) n T Λ) (cap : D → ℝ) :
    IsStoppingTime E.ground.filtration (writerExit E.supportHistory coord cap) := by
  apply isStoppingTime_nativeTime
  · intro c t
    have hm := E.state_adapted t
    have hcoord : StronglyMeasurable[E.ground.filtration t]
        (fun ω ↦ ((E.supportHistory ω).path t).val (coord c)) :=
      ((measurable_pi_apply (coord c)).comp (measurable_subtype_coe.comp hm)).stronglyMeasurable
    convert (continuous_abs.comp_stronglyMeasurable hcoord).sub
      (stronglyMeasurable_const (b := cap c)) using 1
    funext ω
    simp [PhysicalGlobalData.state, PhysicalGlobalData.realPath]
  · intro ω c
    exact ((((continuous_apply (coord c)).comp (E.supportHistory ω).state.continuous).comp
      continuous_subtype_val).abs).sub continuous_const
  · exact isStoppingTime_const _ 0

/-- The coefficient residuals share one original reference source. Their
other original sources remain arbitrary and countable; all residual energy
and event prices are derived through the original local driver equations. -/
theorem residual_bracket_event (E : NativeHistory Ω N n T Λ J)
    {K : Type*} [Fintype K] (coord : K → CoordinateIndex (Fin N) n T Λ)
    (β : K → J → ℝ) (j : J) (support : ∀ k l, l ≠ j → β k l = 0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (b V : K → ℝ)
    (hV : ∀ k, 0 ≤ V k) (hb : ∀ k, 0 ≤ b k) (hpos : ∀ k, V k ≠ 0 → 0 < b k)
    (cap : Set Ω) (hcapm : MeasurableSet cap) {ε : ℝ}
    (hcap : 1 - ε ≤ E.ground.μ.real cap)
    (budget : ∀ ω ∈ cap, ∀ k, comparisonBracket E (coordinateRead (coord k))
      (fun l ↦ haveI := E.ground.probability; constRow E.horizon (β k l)) τ H ω ≤
        ENNReal.ofReal (V k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (ε + ∑ k, bracketPrice (b k) (V k)) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, True ∧ ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ τ ω → ∀ k,
        |(E.supportHistory ω).driver t (coord k) -
          ∑' l, β k l * BrownianFiltration.continuousSources E.ground.brownian ω l t| ≤ b k := by
  have := E.ground.probability
  let r := fun k ↦ singleRow H j
    (constRow (ℱ := E.ground.filtration) (μ := E.ground.μ) H (β k j))
  have sum (k : K) (ω : Ω) (t : ℝ≥0) :
      (∑' l, β k l * BrownianFiltration.continuousSources E.ground.brownian ω l t) =
        β k j * BrownianFiltration.continuousSources E.ground.brownian ω j t := by
    apply tsum_eq_single j
    intro l hl
    rw [support k l hl, zero_mul]
  have coeff : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H), ∀ k l,
        r k l (t, ω) = constRow (ℱ := E.ground.filtration) (μ := E.ground.μ)
          E.horizon (β k l) (t, ω) := by
    have hlarge := ae_time_of_pred (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦
      coeFn_constRow (ℱ := E.ground.filtration) (μ := E.ground.μ) E.horizon (β k l))
    have hsmall := ae_time_of_pred (ae_all_iff.mpr fun k ↦
      singleRow_const_coe (ℱ := E.ground.filtration) (μ := E.ground.μ) H j (β k j))
    filter_upwards [hlarge, hsmall] with ω hl hs
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hl, hs]
      with t hl hs k l
    rw [hl k l, hs k l]
    by_cases he : l = j
    · simp [he]
    · simp [he, support k l he]
  have ident : ∀ᵐ ω ∂E.ground.μ, ∀ k,
      (∀ t ≤ H, rowCont E.brownian H (r k) t ω =
        ∑' l, β k l * BrownianFiltration.continuousSources E.ground.brownian ω l t) ∧
      innovationBracket E (coordinateRead (coord k)) H (r k) τ ω =
        comparisonBracket E (coordinateRead (coord k))
          (fun l ↦ constRow E.horizon (β k l)) τ H ω := by
    filter_upwards [coeff, ae_all_iff.mpr fun k ↦ rowCont_single_const E.brownian H j (β k j)]
      with ω hc hr k
    refine ⟨fun t ht ↦ (hr k t ht).trans (sum k ω t).symm, ?_⟩
    apply lintegral_congr_ae
    filter_upwards [hc] with t ht
    apply tsum_congr
    intro l
    by_cases hm : (t, ω) ∈ stopSet τ
    · simp only [indicator_of_mem hm, ht k l]
    · simp only [indicator_of_notMem hm]
  obtain ⟨good, hm, hgc, hgp, hmass⟩ := finite_certificate_event E.ground.μ cap hcapm hcap
    (fun k ↦ {ω | (∃ t ≤ H, b k < |innovation E (coordinateRead (coord k)) H (r k) τ t ω|) ∧
      innovationBracket E (coordinateRead (coord k)) H (r k) τ ω ≤ ENNReal.ofReal (V k)})
    (fun k ↦ bracketPrice (b k) (V k))
    (fun k ↦ native_innovation_tail E (coordinateRead (coord k)) H (r k) τ hτ (hV k) (hb k) (hpos k)) ident
  refine ⟨good, hm, hgc, hmass, fun ω hω ↦ ⟨trivial, ?_⟩⟩
  intro t ht htτ k
  have hsmall : |innovation E (coordinateRead (coord k)) H (r k) τ t ω| ≤ b k := by
    apply le_of_not_gt
    intro hn
    apply (hgp ω hω).2 k
    exact ⟨⟨t, ht, hn⟩, by rw [((hgp ω hω).1 k).2]; exact budget ω (hgc hω) k⟩
  change |linearNoise E (coordinateRead (coord k)) (stopTime (τ ω) t) ω -
    rowCont E.brownian H (r k) (stopTime (τ ω) t) ω| ≤ b k at hsmall
  rw [stopTime_of_le htτ, ((hgp ω hω).1 k).1 t ht] at hsmall
  simpa only [linearNoise, coordinate_read_sum] using hsmall

end
end MindFormal.CountableScopeRepair
