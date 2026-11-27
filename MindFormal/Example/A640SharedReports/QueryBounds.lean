import MindFormal.Example.A640SharedReports.TargetComparison
import MindFormal.Example.A640SharedReports.Blank
import MindFormal.Tools.A640SharedReports.PiecewiseConv
import MindFormal.Tools.RedundantPrice.Held

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem ref_target_shift_integrable (i:Fin 3) {a t:ℝ}
    (ha:0≤a) (ht:0≤t) (hH:a+t≤H):
    IntervalIntegrable (fun s ↦ R.target i (a+s)) volume 0 t:=by
  have hi:=((learningReference_target_integrable R i).mono_set
    (show uIcc a (a+t)⊆uIcc 0 (H:ℝ) by
      rw [uIcc_of_le (by linarith : a≤a+t),uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc ha hH)).comp_add_left a
  simpa only [sub_self,add_sub_cancel_left] using hi

theorem ref_full_target (t:ℝ) (i:Fin 3):
    R.target i t=fullTarget (if floor then 12 else 1) (R.input t) (refX R t) (refW R t) i:=
  ref_target_formula R t i

/-- A stage retains its entering activity; only the complete normalized
pool and signed-bank bound are used to derive this activity cap. -/
theorem ref_query_activity_cap (hstart:R.start.val=0) {a h K E C:ℝ}
    (ha:0≤a) (_hh:0≤h) (hH:a+h≤H) (hK:0≤K) (hE:0≤E)
    (_hC:0≤C) (hcalc:E/(if floor then 12 else 1)+12*K/(if floor then 12 else 1)≤C)
    (hxstart:∀ i,refX R a i≤C)
    (hu:∀ s∈Ioo a (a+h),∀ i,R.input s i≤E)
    (hW:∀ s∈Ioo a (a+h),∀ i j,|refW R s i j|≤K):
    ∀ t∈Icc 0 h,∀ i,|refX R (a+t) i|≤C:=by
  have hσ:(0:ℝ)<(if floor then 12 else 1):=by cases floor <;> norm_num
  intro t ht i
  rw [abs_of_nonneg (ref_activity_nonnegative R _ i),ref_activity_from R i ha ht.1 (by linarith [ht.2])]
  have htarget:∀ s∈Ioo 0 t,R.target i (a+s)≤C:=by
    intro s hs
    have hsH:a+s∈Icc (0:ℝ) H:=⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
    have hs':a+s∈Ioo a (a+h):=⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
    have hn:∀ j,0≤R.input (a+s) j:=R.input_nonnegative _ hsH
    rw [ref_full_target]
    have hd:=full_target_bank_distance hσ hK (by norm_num : (0:ℝ)≤1)
      (R.input (a+s)) (refX R (a+s)) (refW R (a+s)) 0
      (fun j ↦ ref_activity_unit R hstart hsH j)
      (by simpa only [Pi.zero_apply,sub_zero] using hW (a+s) hs') i
    rw [full_target_zero_bank _ _ _ hn] at hd
    simp only [mul_one] at hd
    have hb:=held_target_upper hσ hE (R.input (a+s)) hn (hu (a+s) hs') i
    have hd':fullTarget (if floor then 12 else 1) (R.input (a+s)) (refX R (a+s)) (refW R (a+s)) i≤
        E/(if floor then 12 else 1)+12*K/(if floor then 12 else 1):=by
      nlinarith [(abs_le.mp hd).2]
    exact hd'.trans hcalc
  have hi:=ref_target_shift_integrable R i ha ht.1 (by linarith [ht.2])
  have hb:=expConv_mono_open (comparisonData floor).activity.ν_pos ht.1
    (hxstart i) _ (fun _ ↦ C) hi intervalIntegrable_const htarget
  have he:expConv (comparisonData floor).activity.ν C (fun _ ↦ C) t=C:=by
    rw [RedundantPrice.convolution_held (comparisonData floor).activity.ν_pos]
    simp only [RedundantPrice.held]
    ring
  exact hb.trans_eq he

end
end MindFormal.A640SharedReports.Source
