import MindFormal.Example.AstraCarried.CalendarBank

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

theorem calendarRelation_measurable (P : Parameters)
    {x r U : ℝ → Fin N → ℝ} (hx : Measurable x) (hr : Measurable r)
    (hU : Measurable U) : Measurable (Function.uncurry (calendarRelation P x r U)) := by
  apply Measurable.of_eval
  intro ij
  unfold Function.uncurry calendarRelation
  fun_prop

/-- The same existing solver constructs the step-calendar comparison
bank. Discontinuous block switches affect its coefficients, not its state.
It is a comparison bank; D4 and the paid activity controls belong to the
continuous native preparation and are charged separately. -/
theorem measurable_bank_exists (P : Parameters) {H X R Ub : ℝ}
    (hH : 0 ≤ H) (hX : 0 ≤ X) (hR : 0 ≤ R) (hUb : 0 ≤ Ub)
    (x r U : ℝ → Fin N → ℝ) (hx : Measurable x) (hr : Measurable r)
    (hU : Measurable U)
    (hxB : ∀ t ∈ Icc 0 H, ∀ i, |x t i| ≤ X)
    (hrB : ∀ t ∈ Icc 0 H, ∀ i, |r t i| ≤ R)
    (hUB : ∀ t ∈ Icc 0 H, ∀ i, |U t i| ≤ Ub) (W₀ : RelationBank N) :
    ∃ W : ℝ → RelationBank N, Continuous W ∧ W 0 = W₀ ∧
      (∀ t ∈ Icc 0 H, W t = W₀ + ∫ s in (0 : ℝ)..t,
        calendarRelation P x r U s (W s)) ∧
      IntervalIntegrable (fun s ↦ calendarRelation P x r U s (W s)) volume 0 H := by
  let b := calendarRelation P x r U
  let L : ℝ≥0 := ⟨calendarRelationL N P X R, calendarRelationL_nonneg N P hX hR⟩
  let M : ℝ := (P.m : ℝ) * R * ((1 / 10) * Ub + (9 / 10) * X)
  have hm : Measurable (Function.uncurry b) := calendarRelation_measurable P hx hr hU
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
  refine ⟨w, (W.IccExtend hH).continuous, ?_, heq, hi W⟩
  simpa only [intervalIntegral.integral_same, add_zero] using heq 0 ⟨le_rfl, hH⟩

end
end MindFormal.AstraCarried
