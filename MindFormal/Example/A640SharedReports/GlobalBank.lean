import MindFormal.Example.A640SharedReports.ZeroReferenceValues
import MindFormal.Example.A640SharedReports.QueryClosure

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

/-- A loose global enclosure used only to justify the subsequent native
first-contact comparison. It does not supply the acquired small bank. -/
theorem reference_bank_unit (hstart:R.start.val=0) (hH:(H:ℝ)≤2)
    (hu:∀ t∈Icc (0:ℝ) H,∀ i,R.input t i≤3):
    ∀ t∈Icc (0:ℝ) H,∀ i j,|refW R t i j|<1:=by
  let x:ℝ→(Fin 3×Fin 3→ℝ):=fun t p ↦ refW R t p.1 p.2
  have hxc:Continuous x:=by have hc:=refW_continuous R;dsimp [x];fun_prop
  have hx0:x 0=0:=by ext p;exact congrFun (ref_zero R hstart) (.inl p)
  have hc:=coordinate_cap_close (T:=(H:ℝ)) (δ:=1/100)
    H.coe_nonneg (by norm_num) (fun _:Fin 3×Fin 3 ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    x (fun _ ↦ 0) hxc hx0 (fun _ _ _ ↦ by simp) (by
      intro t ht hs p
      have hb:=ref_relation_distance_bound R hstart p.1 p.2 le_rfl ht.1 (by simpa only [zero_add] using ht.2)
        (D:=4*teachingGain) (fun s hst ↦ by
          simp only [zero_add] at hst
          have hsu:s∈Icc (0:ℝ) H:=⟨hst.1.le,hst.2.le.trans ht.2⟩
          have hh:=query_relation_bound (β:=1/2) (m:=teachingGain)
            (X:=1) (K:=1) (E:=3) (by norm_num) (by norm_num) teachingGain_positive.le
            (by norm_num) (by norm_num) (by norm_num)
            (R.input s) (refX R s) (refR R s) (refW R s)
            (fun i ↦ by rw [abs_of_nonneg (R.input_nonnegative s hsu i)];exact hu s hsu i)
            (fun i ↦ ref_activity_unit R hstart hsu i)
            (fun i ↦ ref_trace_unit R hstart hsu i)
            (fun i j ↦ (hs s ⟨hst.1.le,hst.2.le⟩ (i,j)).trans_eq (by simp)) p.1 p.2
          have he:refWriter R s p.1 p.2=
              relationWriter (1/2) teachingGain (R.input s) (refX R s) (refR R s) (refW R s) p.1 p.2:=by
            rw [relationWriter_expanded];unfold refWriter;ring
          rw [he]
          convert hh using 1
          norm_num
          ring)
      have hww:refW R 0 p.1 p.2=0:=congrFun (ref_zero R hstart) (.inl p)
      rw [hww,sub_zero,zero_add] at hb
      change |refW R t p.1 p.2-0|≤1/100
      rw [sub_zero]
      apply hb.trans
      have hm:=teachingGain_upper
      nlinarith [ht.1,ht.2])
  exact fun t ht i j ↦ by simpa only [x,Pi.zero_apply,sub_zero] using hc.1 t ht (i,j)

end
end MindFormal.A640SharedReports.Source
