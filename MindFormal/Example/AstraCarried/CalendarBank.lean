import MindFormal.Example.AstraCarried.CalendarDrift
set_option linter.style.header false

/-! The full bank construction reuses the installed CoholdingCalendar proof,
with this independent family's primitive parameters and native run. -/


namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N : ℕ}

set_option maxHeartbeats 1000000 in
-- Elaborate the existing finite-vector fixed point and its coordinate primitives together.
/-- Construct the entire carried full-II bank for a prescribed finite
continuous activity, D4 and drive calendar. The only bank datum is its
entering bank. No intermediate matrix, terminal link, row solution or
event inclusion is a hypothesis. The underlying solver is unchanged. -/
theorem calendar_bank_exists (P : Parameters) {H X R Ub : ℝ}
    (hH : 0 ≤ H) (hX : 0 ≤ X) (hR : 0 ≤ R) (hUb : 0 ≤ Ub)
    (x r U : ℝ → Fin N → ℝ) (hx : Continuous x) (hr : Continuous r)
    (hU : Continuous U)
    (hxB : ∀ t ∈ Icc 0 H, ∀ i, |x t i| ≤ X)
    (hrB : ∀ t ∈ Icc 0 H, ∀ i, |r t i| ≤ R)
    (hUB : ∀ t ∈ Icc 0 H, ∀ i, |U t i| ≤ Ub) (W₀ : RelationBank N) :
    ∃ W : ℝ → RelationBank N, Continuous W ∧ W 0 = W₀ ∧
      (∀ t ∈ Icc 0 H, W t = W₀ + ∫ s in (0 : ℝ)..t,
        calendarRelation P x r U s (W s)) ∧
      (∀ ij, AbsolutelyContinuousOnInterval (fun t ↦ W t ij) 0 H) ∧
      ∀ t ∈ Icc 0 H, HasDerivWithinAt W (calendarRelation P x r U t (W t))
        (Icc 0 H) t := by
  let b := calendarRelation P x r U
  let L : ℝ≥0 := ⟨calendarRelationL N P X R, calendarRelationL_nonneg N P hX hR⟩
  let M : ℝ := (P.m : ℝ) * R * ((1 / 10) * Ub + (9 / 10) * X)
  have hm : Measurable (Function.uncurry b) :=
    (calendarRelation_continuous P hx hr hU).measurable
  have hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t) := by
    intro t ht
    exact calendarRelation_lipschitz P x r U hX hR (hxB t ht) (hrB t ht)
  have hM : ∀ t ∈ Icc 0 H, ‖b t 0‖ ≤ M := by
    intro t ht
    exact calendarRelation_zero_bound P x r U hX hR hUb (hxB t ht) (hrB t ht) (hUB t ht)
  let hi := timeDrift_intervalIntegrable hH b hm hL M hM
  obtain ⟨W, hW, _⟩ := timeReflectedODE_global_lipschitz hH (fun _ ↦ false)
    b hm hL M hM W₀ 0
  let w := W.IccExtend hH
  have hw : Continuous w := (W.IccExtend hH).continuous
  have hreflection (f : C(HorizonTime H, RelationBank N)) :
      productReflection (fun _ ↦ false) f = f := by
    ext t ij
    simp [productReflection, pathCoordinate]
  have heq (t : ℝ) (ht : t ∈ Icc 0 H) :
      w t = W₀ + ∫ s in (0 : ℝ)..t, b s (w s) := by
    change timeReflectedPicard hH (fun _ ↦ false) b hi W₀ 0 W = W at hW
    rw [timeReflectedPicard, hreflection] at hW
    have he := congrArg (fun f : C(HorizonTime H, RelationBank N) ↦ f ⟨t, ht⟩) hW
    rw [show w t = W ⟨t, ht⟩ from Set.IccExtend_val hH W ⟨t, ht⟩]
    change W₀ + (∫ s in (0 : ℝ)..t, b s (w s)) + 0 = W ⟨t, ht⟩ at he
    simpa only [add_zero] using he.symm
  have hbc : Continuous (fun t ↦ b t (w t)) :=
    (calendarRelation_continuous P hx hr hU).comp (continuous_id.prodMk hw)
  have hac (ij : Fin N × Fin N) :
      AbsolutelyContinuousOnInterval (fun t ↦ w t ij) 0 H := by
    have hc : Continuous (fun t ↦ b t (w t) ij) := (continuous_apply ij).comp hbc
    have hI : IntervalIntegrable (fun t ↦ b t (w t) ij) volume 0 H := hc.intervalIntegrable 0 H
    have hp : AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, b s (w s) ij) 0 H :=
      hI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hs : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ W₀ ij) 0 H :=
      (LipschitzWith.const (W₀ ij)).lipschitzOnWith.absolutelyContinuousOnInterval
    apply (hs.add hp).congr
    intro t ht
    rw [uIcc_of_le hH] at ht
    have hproj := (ContinuousLinearMap.proj ij : RelationBank N →L[ℝ] ℝ).intervalIntegral_comp_comm
      (show IntervalIntegrable (fun s ↦ b s (w s)) volume 0 t from hbc.intervalIntegrable 0 t)
    change (∫ s in (0 : ℝ)..t, b s (w s) ij) =
      (∫ s in (0 : ℝ)..t, b s (w s)) ij at hproj
    change W₀ ij + (∫ s in (0 : ℝ)..t, b s (w s) ij) = w t ij
    rw [hproj]
    exact (congrArg (fun z : RelationBank N ↦ z ij) (heq t ht)).symm
  refine ⟨w, hw, ?_, heq, hac, ?_⟩
  · simpa only [intervalIntegral.integral_same, add_zero] using heq 0 ⟨le_rfl, hH⟩
  · intro t ht
    exact (((hbc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add W₀).hasDerivWithinAt
      (s := Icc 0 H)).congr_of_mem heq ht

end
end MindFormal.AstraCarried
