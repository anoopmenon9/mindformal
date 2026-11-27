import MindFormal.Example.A640SharedReports.BlankTarget
import MindFormal.Example.A640SharedReports.TrainingBounds
import MindFormal.Tools.A617Judgment.SupportTraceEnvelope
import MindFormal.Tools.A617Judgment.SupportBlankWriterBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem ref_trace_nonnegative (t:ℝ) (i:Fin 3):0≤refR R t i:=
  (R.realPath t).property.2 i ()

theorem ref_relation_distance_bound (hstart:R.start.val=0) (i j:Fin 3)
    {a t D:ℝ} (ha:0≤a) (ht:0≤t) (hH:a+t≤H)
    (hD:∀ s∈Ioo a (a+t),|refWriter R s i j|≤D):
    |refW R (a+t) i j-refW R a i j|≤t*D:=by
  rw [ref_relation_increment R hstart i j ha (by linarith) hH]
  have hi:IntervalIntegrable (fun s ↦ refWriter R s i j) volume a (a+t):=
    (ref_writer_integrable R i j).mono_set (by
      rw [uIcc_of_le (by linarith : a≤a+t),uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc ha hH)
  apply (intervalIntegral.abs_integral_le_integral_abs (by linarith : a≤a+t)).trans
  calc
    _ ≤ ∫ _s in a..a+t,D:=intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
      hi.abs intervalIntegrable_const hD
    _ = _:=by simp

theorem ref_writer_blank_bound {s X Y K:ℝ} (hX:0≤X) (hY:0≤Y) (hK:0≤K)
    (hu:R.input s=0) (hx:∀ i,|refX R s i|≤X) (hr:∀ i,|refR R s i|≤Y)
    (hW:∀ i j,|refW R s i j|≤K) (i j:Fin 3):
    |refWriter R s i j|≤teachingGain*(((3/2)*K+1/2)*Y*X+(1/2)*K*X):=by
  have he:refWriter R s i j=relationWriter (1/2) teachingGain 0 (refX R s) (refR R s) (refW R s) i j:=by
    rw [relationWriter_expanded]
    simp only [refWriter,hu,Pi.zero_apply]
    ring
  rw [he]
  convert blank_relation_bound (β:=1/2) (m:=teachingGain) (by norm_num) (by norm_num)
    teachingGain_positive.le hX hY hK _ _ _ hx hr hW i j using 1
  norm_num

theorem ref_blank_activity {a h X K:ℝ} (ha:0≤a) (hh:0≤h) (hH:a+h≤H)
    (hX:0≤X) (hK:0≤K) (hK1:3*K<1)
    (hstart:∀ i,refX R a i≤X)
    (hu:∀ s∈Ioo a (a+h),R.input s=0)
    (hW:∀ s∈Ioo a (a+h),∀ i j,|refW R s i j|≤K):
    ∀ t∈Icc 0 h,∀ i,refX R (a+t) i≤X*Real.exp (-1000000*(1-3*K)*t):=by
  have he:=ref_query_enclosure R ha hh hH (le_rfl : (0:ℝ)≤0) (by positivity) hK1 hX 0
    (fun i ↦ by simpa only [Pi.zero_apply,sub_zero,abs_of_nonneg (ref_activity_nonnegative R a i)] using hstart i)
    (fun s hs i ↦ by
      simp only [Pi.zero_apply,sub_zero,zero_add]
      have hnon:0≤R.target i s:=le_max_right _ _
      calc
        |R.target i s| = R.target i s:=abs_of_nonneg hnon
        _ ≤ _:=by
          simpa only [Pi.sub_apply,Pi.zero_apply,sub_zero] using ref_blank_target R hK (hu s hs) (hW s hs) i)
  intro t ht i
  have hb:=he t ht i
  change |refX R (a+t) i-0|≤X*Real.exp (-1000000*(1-3*K)*t)+0/(1-3*K) at hb
  simp only [sub_zero,zero_div,add_zero] at hb
  exact (le_abs_self (refX R (a+t) i)).trans hb

theorem ref_blank_trace (hstart:R.start.val=0) {a h X K:ℝ}
    (ha:0≤a) (hh:0≤h) (hH:a+h≤H) (hX:0≤X) (hK:0≤K) (hK1:3*K<1)
    (hxstart:∀ i,refX R a i≤X) (hrstart:∀ i,refR R a i≤X)
    (hu:∀ s∈Ioo a (a+h),R.input s=0)
    (hW:∀ s∈Ioo a (a+h),∀ i j,|refW R s i j|≤K):
    ∀ t∈Icc 0 h,∀ i,refR R (a+t) i≤
      X*(1+1000000*t)*Real.exp (-1000000*(1-3*K)*t):=by
  have hxb:=ref_blank_activity R ha hh hH hX hK hK1 hxstart hu hW
  intro t ht i
  rw [ref_trace_from R hstart i ha ht.1 (by linarith [ht.2])]
  have hx:Continuous (fun s ↦ refX R (a+s) i):=by
    have hc:=refX_continuous R
    fun_prop
  have he:=trace_envelope (γ:=1000000*(1-3*K)) (c:=1000000*(1-3*K))
    (e:=0) (by norm_num : (0:ℝ)<1000000) ht.1 (by nlinarith) le_rfl hX le_rfl
    (hrstart i) _ hx (fun s hs ↦ by
      simpa only [blankXEnvelope,add_zero,neg_mul] using hxb s ⟨hs.1,hs.2.trans ht.2⟩ i)
  simpa only [blankREnvelope,add_zero,neg_mul] using he

theorem ref_blank_caps (hstart:R.start.val=0) {a h X K:ℝ}
    (ha:0≤a) (hh:0≤h) (hH:a+h≤H) (hX:0≤X) (hK:0≤K) (hK1:3*K<1)
    (hxstart:∀ i,refX R a i≤X) (hrstart:∀ i,refR R a i≤X)
    (hu:∀ s∈Ioo a (a+h),R.input s=0)
    (hW:∀ s∈Ioo a (a+h),∀ i j,|refW R s i j|≤K):
    ∀ t∈Icc 0 h,∀ i,|refX R (a+t) i|≤X ∧ |refR R (a+t) i|≤X:=by
  have hxb:=ref_blank_activity R ha hh hH hX hK hK1 hxstart hu hW
  have hxc:∀ t∈Icc 0 h,∀ i,refX R (a+t) i≤X:=by
    intro t ht i
    have he:Real.exp (-1000000*(1-3*K)*t)≤1:=Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    exact (hxb t ht i).trans (by nlinarith)
  intro t ht i
  refine ⟨by rw [abs_of_nonneg (ref_activity_nonnegative R _ i)];exact hxc t ht i,?_⟩
  rw [abs_of_nonneg (ref_trace_nonnegative R _ i),ref_trace_from R hstart i ha ht.1 (by linarith [ht.2])]
  have hx:Continuous (fun s ↦ refX R (a+s) i):=by
    have hc:=refX_continuous R
    fun_prop
  have hb:=expConv_bounds (by norm_num : (0:ℝ)<1000000) ht.1
    (ref_trace_nonnegative R a i) (hx.intervalIntegrable 0 t)
    (fun s _ ↦ ref_activity_nonnegative R (a+s) i) (fun s hs ↦ hxc s ⟨hs.1,hs.2.trans ht.2⟩ i)
  exact hb.2.trans (max_le (hrstart i) le_rfl)

end
end MindFormal.A640SharedReports.Source
