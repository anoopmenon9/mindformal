import MindFormal.Example.A641Practice.JointField

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Joint
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)

/-- This compares the complete native II increments, rather than
substituting an averaged occupation or held cue profile. -/
theorem learned_links (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (joint : Bool) (hd : G.data=(mind scale noise).drift) (hi : G.state 0=initial.val)
    (hu : ∀ t∈Icc (0:ℝ) duration,∀ i,G.input t i∈Icc (0:ℝ) 10)
    (hinput : ∀ t∈Ioc (0:ℝ) duration,G.input t=teaching joint t)
    (hfocus : ∀ t∈Icc (0:ℝ) duration,G.pulse t=heldMode (some 1))
    (hnoise : ∀ t∈Icc (0:ℝ) duration,∀ c,|G.driver t.toNNReal c| ≤ allowance)
    (j : Fin 6) (hj : j=1 ∨ j=2) :
    if joint then scale*duration/20 < mindRelation (G.state duration) 0 j
    else mindRelation (G.state duration) 0 j < scale*duration/20 := by
  have he := enclosure G hd hi hu hnoise
  have hf (t : ℝ) (ht : t∈Ioc (0:ℝ) duration) :=
    field_bounds noise (G.state t) (G.input t) (G.pulse t)
      (he t ⟨ht.1.le,ht.2⟩).1 (he t ⟨ht.1.le,ht.2⟩).2.1
      (he t ⟨ht.1.le,ht.2⟩).2.2.1 (he t ⟨ht.1.le,ht.2⟩).2.2.2.1
      (by rw [hfocus t ⟨ht.1.le,ht.2⟩];norm_num [heldMode])
      j ((he t ⟨ht.1.le,ht.2⟩).2.2.2.2 j hj)
  have hiw : mindRelation (G.state 0) 0 j=0 := by rw [hi];rfl
  have hinc := physicalGlobal_increment G (.inl (0,j)) rfl le_rfl (by norm_num [duration] : 0 ≤ duration)
  simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at hinc
  change mindRelation (G.state duration) 0 j-mindRelation (G.state 0) 0 j=_ at hinc
  rw [hiw,sub_zero] at hinc
  have hn := abs_le.mp (hnoise duration ⟨by norm_num [duration],le_rfl⟩ (.inl (0,j)))
  have hint := physicalGlobal_drift_coordinate_integrable G (.inl (0,j)) le_rfl
    (by norm_num [duration] : 0 ≤ duration)
  cases joint
  · simp only [Bool.false_eq_true,ite_false]
    have hib := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num [duration] : 0 ≤ duration)
      hint (intervalIntegrable_const (c:=scale/100)) (by
        intro t ht
        rw [hd]
        apply (le_abs_self _).trans ((hf t ⟨ht.1,ht.2.le⟩).1 ?_)
        rw [hinput t ⟨ht.1,ht.2.le⟩]
        simp only [teaching,show 0 ≤ t ∧ t ≤ duration from ⟨ht.1.le,ht.2.le⟩,
          Bool.false_eq_true,ite_false]
        split_ifs <;> norm_num)
    rw [intervalIntegral.integral_const] at hib
    norm_num only [sub_zero,smul_eq_mul] at hib
    norm_num [scale,duration,allowance] at hn hib hinc ⊢
    linarith
  · simp only [ite_true]
    have hib := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num [duration] : 0 ≤ duration)
      (intervalIntegrable_const (c:=scale/10)) hint (by
        intro t ht
        rw [hd]
        apply (hf t ⟨ht.1,ht.2.le⟩).2
        rw [hinput t ⟨ht.1,ht.2.le⟩]
        simp [teaching,ht.1.le,ht.2.le])
    rw [intervalIntegral.integral_const] at hib
    norm_num only [sub_zero,smul_eq_mul] at hib
    norm_num [scale,duration,allowance] at hn hib hinc ⊢
    linarith

end
end MindFormal.A641Practice.Joint
