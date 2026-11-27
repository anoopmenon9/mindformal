import MindFormal.Example.A640SharedReports.GlobalBank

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

/-- A bound on both full relation writers at unit activity and trace.
The stage's input bound is kept separate for blank and export accounting. -/
theorem unit_writer_bound (hstart:R.start.val=0) {s E:ℝ}
    (hs:s∈Icc (0:ℝ) H) (hE:0≤E) (hu:∀ i,R.input s i≤E)
    (hW:∀ i j,|refW R s i j|≤3/100000) (i j:Fin 3):
    |refWriter R s i j|≤teachingGain*(E/2+1/2+6/100000):=by
  have heq:refWriter R s i j=relationWriter (1/2) teachingGain (R.input s)
      (refX R s) (refR R s) (refW R s) i j:=by
    rw [relationWriter_expanded];unfold refWriter;ring
  rw [heq]
  convert query_relation_bound (β:=1/2) (m:=teachingGain) (X:=1) (K:=3/100000)
    (E:=E) (by norm_num) (by norm_num) teachingGain_positive.le (by norm_num)
    (by norm_num) hE _ _ _ _
    (fun k ↦ by rw [abs_of_nonneg (R.input_nonnegative s hs k)];exact hu k)
    (ref_activity_unit R hstart hs) (ref_trace_unit R hstart hs) hW i j using 1
  norm_num
  ring_nf
  simp

def stageWriteAllowance (h E:ℝ):ℝ:=h*(824/1000000)*(E/2+1/2+6/100000)

/-- A short actual stage keeps the signed bank by first contact. The
unit activity and trace bounds come from their complete equations. -/
theorem short_write_closed (hstart:R.start.val=0) {a h E:ℝ}
    (ha:0≤a) (hh:0≤h) (hH:a+h≤H) (hE:0≤E)
    (hsmall:stageWriteAllowance h E<1/1000000)
    (hWstart:∀ i j,|refW R a i j|≤11/1000000)
    (hu:∀ s∈Ioo a (a+h),∀ i,R.input s i≤E):
    (∀ t∈Icc 0 h,∀ i j,|refW R (a+t) i j-refW R a i j|<1/1000000) ∧
    (∀ t∈Icc 0 h,∀ i j,|refW R (a+t) i j-refW R a i j| ≤ stageWriteAllowance h E):=by
  let x:ℝ→(Fin 3×Fin 3→ℝ):=fun t p ↦ refW R (a+t) p.1 p.2-refW R a p.1 p.2
  have hxc:Continuous x:=by have hc:=refW_continuous R;dsimp [x];fun_prop
  have hx0:x 0=0:=by ext p;simp [x]
  have hδ:0 ≤ stageWriteAllowance h E:=by unfold stageWriteAllowance;positivity
  have hc:=coordinate_cap_close (T:=h) (δ:=stageWriteAllowance h E) hh hδ
    (fun _:Fin 3×Fin 3 ↦ 1/1000000) (fun _ ↦ 0) (fun _ ↦ by norm_num)
    (fun _ ↦ le_rfl) (fun _ ↦ by simpa only [zero_add] using hsmall) x (fun _ ↦ 0) hxc hx0
    (fun _ _ _ ↦ by simp) (by
      intro t ht hstop p
      have hb:=ref_relation_distance_bound R hstart p.1 p.2 ha ht.1
        (by linarith [ht.2])
        (D:=teachingGain*(E/2+1/2+6/100000)) (fun s hs ↦ by
          apply unit_writer_bound R hstart ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩ hE
            (hu s ⟨hs.1,by linarith [hs.2,ht.2]⟩)
          intro i j
          have ht':s-a∈Icc 0 t:=⟨by linarith [hs.1],by linarith [hs.2]⟩
          have hd:=hstop (s-a) ht' (i,j)
          change |refW R (a+(s-a)) i j-refW R a i j|≤1/1000000 at hd
          simp only [add_sub_cancel] at hd
          have hh':=abs_add_le (refW R s i j-refW R a i j) (refW R a i j)
          rw [sub_add_cancel] at hh'
          linarith [hWstart i j])
      have hm:=mul_le_mul_of_nonneg_right teachingGain_upper.le
        (show 0≤E/2+1/2+6/100000 by positivity)
      have hm':=mul_le_mul_of_nonneg_left hm ht.1
      have ht':=mul_le_mul_of_nonneg_right ht.2
        (show 0≤(824/1000000:ℝ)*(E/2+1/2+6/100000) by positivity)
      change |refW R (a+t) p.1 p.2-refW R a p.1 p.2-0|≤_
      rw [sub_zero]
      exact hb.trans (hm'.trans (by simpa only [stageWriteAllowance,mul_assoc] using ht')))
  exact ⟨fun t ht i j ↦ hc.1 t ht (i,j),fun t ht i j ↦ by
    simpa only [Pi.zero_apply,sub_zero] using hc.2 t ht (i,j)⟩

end
end MindFormal.A640SharedReports.Source
