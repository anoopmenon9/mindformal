import MindFormal.Example.ResponsiveSearch.Certificate
import MindFormal.Run.ResponsivePerturbation.Reference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Verified responsive references exported to the finite-deadline consumers.
All native histories and returned inputs are computed by the original solver. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Source-specific native deterministic data, with the full admitted drift
and any of the already verified source response selectors. -/
def referenceData (a : ℚ) (xj : ℝ)
    (select : ℝ → FiniteActionHistory (Fin 3) → Fin 3)
    (hs : Measurable (Function.uncurry select)) : PhysicalGlobalData 3 2 Unit Unit where
  data := (mind 1 a).drift
  regular := canonicalPresence_regular_of_primitives _
    (regular (by norm_num : (0:ℝ)<1) a)
    (admission (by norm_num : (0:ℝ)<1) a).presence_derivative_lipschitz
  rate_nonneg := fun l ↦ (admission (by norm_num : (0:ℝ)<1) a).rate_positive l |>.le
  start := start xj
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun t h ↦ presentation (select t h)
  measurable := by
    intro h _
    exact (measurable_of_finite presentation).comp (hs.comp
      ((measurable_id.max measurable_const).prodMk
        (actionPast_measurable.comp
          ((measurable_id.max measurable_const).prodMk measurable_const))))
  nonnegative := fun _ _ _ _ ↦ presentation_nonnegative _
  bounded := fun _ _ _ _ ↦ ⟨4,by norm_num,fun _ _ ↦ presentation_bound _⟩
  pause := (mind 1 a).pause
  pause_pos := (admission (by norm_num : (0:ℝ)<1) a).pause_positive
  reads := (mind 1 a).reads

/-- The verified reference exists for every source response delay, and for the
separate deterministic discontinuity selector, without a supplied solution. -/
def nativeReference (a : ℚ) (xj : ℝ)
    (select : ℝ → FiniteActionHistory (Fin 3) → Fin 3)
    (hs : Measurable (Function.uncurry select)) (H : ℝ≥0) :
    LearningReference (mind 1 a).drift H :=
  ResponsivePerturbation.reference (referenceData a xj select hs) rfl H

/-- The full primitive coefficient box closes also on each native reference. -/
theorem reference_box (a : ℚ) (xj : ℝ) (hxj : xj ≤ 4/5)
    (select : ℝ → FiniteActionHistory (Fin 3) → Fin 3)
    (hs : Measurable (Function.uncurry select)) :
    ∀ t ∈ Icc (0:ℝ) 1,
      InCorridorBox (start xj).val 1 1 (9/1000) (4/5)
        ((referenceData a xj select hs).state t) := by
  let R := referenceData a xj select hs
  have hstart : R.state 0 = (start xj).val := physicalGlobal_state_zero R
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : R.input t ∈ inputRange := by
    rw [physicalGlobal_input_eq R 1 t ht]
    exact presentation_mem _
  have hc := R.box_closure (H := 1) (t1 := 1) (X := 1) (Xr := 1)
    (ρW := 9/1000) (ρv := 4/5) (KW := 771/1000000) (Kv := 22/1000)
    (ϖx := 0) (ϖW := 0) (ϖv := 0) (lam := 1) (Ureg := inputRange)
    le_rfl le_rfl (by rw [hstart]; intro i l; norm_num [start,mindTrace])
    (by
      intro l
      norm_num [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data])
    (by norm_num) (by norm_num) hu (by
      rw [hstart]
      intro s hb u q _ hu hq
      obtain ⟨hx,hr,hW,hv⟩ := box_coefficients xj s hb
      exact (writer_bounds 1 a s hx hr hW hv u q hu hq).1) (by
      rw [hstart]
      intro s hb u q _ hu hq i b τ
      cases τ
      obtain ⟨hx,hr,hW,hv⟩ := box_coefficients xj s hb
      exact (writer_bounds 1 a s hx hr hW hv u q hu hq).2 i b)
    (by intros; norm_num [R,referenceData]) (by intros; norm_num [R,referenceData])
    (by intros; norm_num [R,referenceData]) (by norm_num) (by norm_num) (by
      rw [hstart]
      intro i
      have hi : mindActivity (start xj).val i ≤ 4/5 := by
        fin_cases i <;> norm_num [start,mindActivity,max_le_iff]; exact hxj
      have hg : R.data.activity.g = (1/20:ℝ) := by
        norm_num [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data]
      rw [hg]
      norm_num only [mul_zero,add_zero]
      exact max_le (hi.trans (by norm_num)) (by norm_num))
  rw [hstart] at hc
  exact fun t ht ↦ (hc t ht).1

end
end MindFormal.ResponsiveSearch
