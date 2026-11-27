import MindFormal.Example.A640SharedReports.QueryBounds
import MindFormal.Tools.A617Judgment.SupportQueryWriterBounds
import MindFormal.Tools.A617Judgment.SupportCapClosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def queryWriteAllowance:ℝ:=(824/1000000)*(1/40000)*(300032/10000000)

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem ref_trace_cap_from (hstart:R.start.val=0) {a h C:ℝ}
    (ha:0≤a) (_hh:0≤h) (hH:a+h≤H) (_hC:0≤C)
    (hrstart:∀ i,refR R a i≤C)
    (hx:∀ t∈Icc 0 h,∀ i,|refX R (a+t) i|≤C):
    ∀ t∈Icc 0 h,∀ i,|refR R (a+t) i|≤C:=by
  intro t ht i
  rw [abs_of_nonneg (ref_trace_nonnegative R _ i),ref_trace_from R hstart i ha ht.1 (by linarith [ht.2])]
  have hc:Continuous (fun s ↦ refX R (a+s) i):=by
    have hh:=refX_continuous R
    fun_prop
  have hb:=expConv_bounds (by norm_num : (0:ℝ)<1000000) ht.1
    (ref_trace_nonnegative R a i) (hc.intervalIntegrable 0 t)
    (fun s _ ↦ ref_activity_nonnegative R (a+s) i)
    (fun s hs ↦ (le_abs_self _).trans (hx s ⟨hs.1,hs.2.trans ht.2⟩ i))
  exact hb.2.trans (max_le (hrstart i) le_rfl)

theorem ref_writer_query_bound {s:ℝ}
    (hu:∀ i,|R.input s i|≤1/10) (hx:∀ i,|refX R s i|≤1/5)
    (hr:∀ i,|refR R s i|≤1/5) (hW:∀ i j,|refW R s i j|≤1/50000) (i j:Fin 3):
    |refWriter R s i j|≤teachingGain*(300032/10000000):=by
  have he:refWriter R s i j=relationWriter (1/2) teachingGain (R.input s) (refX R s) (refR R s) (refW R s) i j:=by
    rw [relationWriter_expanded]
    unfold refWriter
    ring
  rw [he]
  convert query_relation_bound (β:=1/2) (m:=teachingGain) (X:=1/5) (K:=1/50000) (E:=1/10)
    (by norm_num) (by norm_num) teachingGain_positive.le (by norm_num) (by norm_num) (by norm_num)
    _ _ _ _ hu hx hr hW i j using 1
  norm_num

section
variable (hstart:R.start.val=0) {a:ℝ} (ha:0≤a) (hH:a+1/40000≤H)
  (hxstart:∀ i,refX R a i≤1/5) (hrstart:∀ i,refR R a i≤1/5)
  (hwstart:∀ i j,|refW R a i j|≤11/1000000)
  (hu:∀ s∈Ioo a (a+1/40000),∀ i,R.input s i≤1/10)
include hstart ha hH hxstart hrstart hwstart hu

theorem stopped_query_write {t:ℝ} (ht:t∈Icc 0 (1/40000))
    (hstop:∀ s∈Icc 0 t,∀ i j,|refW R (a+s) i j-refW R a i j|≤1/1000000)
    (i j:Fin 3):|refW R (a+t) i j-refW R a i j|≤queryWriteAllowance:=by
  have hW:∀ s∈Icc 0 t,∀ i j,|refW R (a+s) i j|≤1/50000:=by
    intro s hs k l
    have hh:=abs_add_le (refW R (a+s) k l-refW R a k l) (refW R a k l)
    rw [sub_add_cancel] at hh
    linarith [hstop s hs k l,hwstart k l]
  have htH:a+t≤H:=by linarith [ht.2]
  have hx:=ref_query_activity_cap R hstart ha ht.1 htH (K:=1/50000) (E:=1/10)
    (by norm_num) (by norm_num) (by norm_num) (by cases floor <;> norm_num) hxstart
    (fun s hs ↦ hu s ⟨hs.1,by linarith [hs.2,ht.2]⟩)
    (fun s hs k l ↦ by
      have hh:=hW (s-a) ⟨by linarith [hs.1],by linarith [hs.2]⟩ k l
      simpa only [add_sub_cancel] using hh)
  have hr:=ref_trace_cap_from R hstart ha ht.1 htH (by norm_num) hrstart hx
  have hb:=ref_relation_distance_bound R hstart i j ha ht.1 htH
    (D:=teachingGain*(300032/10000000)) (fun s hs ↦ by
      have hs':s-a∈Icc (0:ℝ) t:=⟨by linarith [hs.1],by linarith [hs.2]⟩
      have hxs:=hx (s-a) hs'
      have hrs:=hr (s-a) hs'
      have hws:=hW (s-a) hs'
      simp only [add_sub_cancel] at hxs hrs hws
      exact ref_writer_query_bound R (fun k ↦ by
        rw [abs_of_nonneg (R.input_nonnegative s ⟨by linarith [hs.1],by linarith [hs.2]⟩ k)]
        exact hu s ⟨hs.1,by linarith [hs.2,ht.2]⟩ k) hxs hrs hws i j)
  have hm:=mul_le_mul_of_nonneg_right teachingGain_upper.le (by norm_num : (0:ℝ)≤300032/10000000)
  have hh:=mul_le_mul_of_nonneg_left hm ht.1
  unfold queryWriteAllowance
  nlinarith [ht.2]

/-- The query is allowed to write throughout. Its acquired bank is retained
by a signed first-exit argument, without a cap in the physical model. -/
theorem query_write_closed:
    (∀ t∈Icc (0:ℝ) (1/40000),∀ i j,|refW R (a+t) i j-refW R a i j|<1/1000000) ∧
    (∀ t∈Icc (0:ℝ) (1/40000),∀ i j,|refW R (a+t) i j-refW R a i j|≤queryWriteAllowance):=by
  let x:ℝ→(Fin 3×Fin 3→ℝ):=fun t p ↦ refW R (a+t) p.1 p.2-refW R a p.1 p.2
  have hxc:Continuous x:=by have hc:=refW_continuous R;dsimp [x];fun_prop
  have hx0:x 0=0:=by ext p;simp [x]
  have hc:=coordinate_cap_close (T:=1/40000) (δ:=queryWriteAllowance)
    (by norm_num) (by norm_num [queryWriteAllowance]) (fun _:Fin 3×Fin 3 ↦ 1/1000000) (fun _ ↦ 0)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num [queryWriteAllowance])
    x (fun _ ↦ 0) hxc hx0 (fun _ _ _ ↦ by simp)
    (fun t ht hs p ↦ by
      simpa only [Pi.zero_apply,sub_zero] using
        stopped_query_write R hstart ha hH hxstart hrstart hwstart hu ht
          (fun s hs' k l ↦ hs s hs' (k,l)) p.1 p.2)
  exact ⟨fun t ht k l ↦ hc.1 t ht (k,l),fun t ht k l ↦ by
    simpa only [Pi.zero_apply,sub_zero] using hc.2 t ht (k,l)⟩

end
end
end MindFormal.A640SharedReports.Source
