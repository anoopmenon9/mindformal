import MindFormal.Example.A640SharedReports.QueryClosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)
  (hstart:R.start.val=0) {a:ℝ} (ha:0≤a) (hH:a+1/40000≤H)
  (hxstart:∀ i,refX R a i≤1/5) (hrstart:∀ i,refR R a i≤1/5)
  (hwstart:∀ i j,|refW R a i j|≤11/1000000)
  (hu:∀ s∈Ioo a (a+1/40000),∀ i,R.input s i≤1/10)
include hstart ha hH hxstart hrstart hwstart hu

theorem query_pool:∀ t∈Icc (0:ℝ) (1/40000),∀ i j,|refW R (a+t) i j|≤1/50000:=by
  have hc:=(query_write_closed R hstart ha hH hxstart hrstart hwstart hu).2
  intro t ht i j
  have hh:=abs_add_le (refW R (a+t) i j-refW R a i j) (refW R a i j)
  rw [sub_add_cancel] at hh
  have hb:=hc t ht i j
  norm_num [queryWriteAllowance] at hb
  linarith [hwstart i j]

theorem query_activity:∀ t∈Icc (0:ℝ) (1/40000),∀ i,|refX R (a+t) i|≤1/5:=by
  apply ref_query_activity_cap R hstart ha (by norm_num) hH (K:=1/50000) (E:=1/10)
    (by norm_num) (by norm_num) (by norm_num) (by cases floor <;> norm_num) hxstart hu
  intro s hs i j
  have hh:=query_pool R hstart ha hH hxstart hrstart hwstart hu (s-a)
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ i j
  simpa only [add_sub_cancel] using hh

theorem query_trace:∀ t∈Icc (0:ℝ) (1/40000),∀ i,|refR R (a+t) i|≤1/5:=
  ref_trace_cap_from R hstart ha (by norm_num) hH (by norm_num) hrstart
    (query_activity R hstart ha hH hxstart hrstart hwstart hu)

end
end MindFormal.A640SharedReports.Source
