import MindFormal.Example.ReceptionExtension.Reference
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

/-- The full-state second-order remainder, from the local field bounds
and the already derived first-exit displacement. No actual-path estimate
or truncated learning equation is a premise. -/
theorem reference_remainder {d : MindDriftData (Fin 2) 2 Unit Unit} {H : ℝ≥0}
    (R : LearningReference d H) {r b L : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hL : 0 ≤ L) (room : b*H < r)
    (field : ∀ t : HorizonTime (H:ℝ), ∀ s : MindState (Fin 2) 2 Unit Unit,
      PhysicalMindState s → ‖s-R.start.val‖ ≤ r →
      ‖assembledDrift d (R.input t) (R.mode t) s‖ ≤ b)
    (lip : ∀ t : HorizonTime (H:ℝ), ∀ s : MindState (Fin 2) 2 Unit Unit,
      PhysicalMindState s → ‖s-R.start.val‖ ≤ r →
      ‖assembledDrift d (R.input t) (R.mode t) s-
        assembledDrift d (R.input t) (R.mode t) R.start.val‖ ≤ L*‖s-R.start.val‖)
    (hi : IntervalIntegrable
      (fun t ↦ assembledDrift d (R.input t) (R.mode t) R.start.val) volume 0 H)
    (t : HorizonTime (H:ℝ)) :
    ‖R.path t-R.start.val-(∫ s in (0:ℝ)..(t:ℝ),
      assembledDrift d (R.input s) (R.mode s) R.start.val)‖ ≤ L*b*(t:ℝ)^2/2 := by
  have hx := reference_displacement R hr hb room field
  have hsub : uIcc (0:ℝ) (t:ℝ) ⊆ uIcc 0 (H:ℝ) := by
    rw [uIcc_of_le t.property.1,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  rw [reference_integral,add_sub_cancel_left,
    ←intervalIntegral.integral_sub (R.integrable.mono_set hsub) (hi.mono_set hsub)]
  calc
    _ ≤ ∫ s in (0:ℝ)..(t:ℝ), L*b*s := by
      apply (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
      apply intervalIntegral.integral_mono_on t.property.1
        ((R.integrable.mono_set hsub).sub (hi.mono_set hsub)).norm
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      intro s hs
      let a : HorizonTime (H:ℝ) := ⟨s,hs.1,hs.2.trans t.property.2⟩
      have hx' : ‖R.path a-R.start.val‖ ≤ r :=
        (hx a).trans ((mul_le_mul_of_nonneg_left a.property.2 hb).trans room.le)
      change ‖assembledDrift d (R.input s) (R.mode s)
        (R.path.IccExtend H.coe_nonneg s)-_‖ ≤ _
      rw [show R.path.IccExtend H.coe_nonneg s=R.path a from Set.IccExtend_of_mem _ _ a.property]
      exact (lip a _ (R.physical a) hx').trans
        (by
          change L*‖R.path a-R.start.val‖ ≤ L*b*s
          calc
            _ ≤ L*(b*s) := mul_le_mul_of_nonneg_left (hx a) hL
            _ = _ := by ring)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      norm_num [integral_id]
      ring

/-- The initial-field integral over the two exact open intervals is
h times each full vector field. Values at the three endpoints have no
integrated effect. -/
theorem calendar_initial_integral (γ ε h : ℝ) (hh : 0 < h) :
    (∫ s in (0:ℝ)..2*h,
      assembledDrift (mind γ ε h).drift (calendar h s) firstFocus start.val)=
    h • assembledDrift (mind γ ε h).drift inputBefore firstFocus start.val+
      h • assembledDrift (mind γ ε h).drift inputAfter firstFocus start.val := by
  let f := fun s ↦ assembledDrift (mind γ ε h).drift (calendar h s) firstFocus start.val
  have hi : IntervalIntegrable f volume 0 (2*h) := by
    have hm : MeasurableSet {s : ℝ | s<h} := measurableSet_lt measurable_id measurable_const
    have he : f=(fun s ↦ if s<h then
        assembledDrift (mind γ ε h).drift inputBefore firstFocus start.val else
        assembledDrift (mind γ ε h).drift inputAfter firstFocus start.val) := by
      funext s
      dsimp [f,calendar]
      split_ifs <;> rfl
    rw [he]
    constructor <;> exact Integrable.piecewise hm
      (integrable_const _).integrableOn (integrable_const _).integrableOn
  have h01 := hi.mono_set (show uIcc (0:ℝ) h ⊆ uIcc 0 (2*h) by
    rw [uIcc_of_le hh.le,uIcc_of_le (by linarith : 0 ≤ 2*h)]
    exact Icc_subset_Icc le_rfl (by linarith))
  have h12 := hi.mono_set (show uIcc h (2*h) ⊆ uIcc (0:ℝ) (2*h) by
    rw [uIcc_of_le (by linarith : h ≤ 2*h),uIcc_of_le (by linarith : 0 ≤ 2*h)]
    exact Icc_subset_Icc hh.le le_rfl)
  change (∫ s in (0:ℝ)..2*h, f s)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals h01 h12]
  have ha : (∫ s in (0:ℝ)..h, f s)=h •
      assembledDrift (mind γ ε h).drift inputBefore firstFocus start.val := by
    calc
      _ = ∫ _s in (0:ℝ)..h,
          assembledDrift (mind γ ε h).drift inputBefore firstFocus start.val := by
        apply intervalIntegral.integral_congr_Ioo_of_le hh.le
        intro s hs
        simp [f,calendar,hs.2]
      _ = _ := by simp
  have hb : (∫ s in h..2*h, f s)=h •
      assembledDrift (mind γ ε h).drift inputAfter firstFocus start.val := by
    calc
      _ = ∫ _s in h..2*h,
          assembledDrift (mind γ ε h).drift inputAfter firstFocus start.val := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro s hs
        simp [f,calendar,not_lt_of_ge hs.1.le]
      _ = _ := by rw [intervalIntegral.integral_const]; congr 1; ring
  rw [ha,hb]

end
end MindFormal.ReceptionExtension
