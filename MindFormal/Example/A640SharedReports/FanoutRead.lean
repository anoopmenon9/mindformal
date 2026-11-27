import MindFormal.Example.A640SharedReports.FanoutDelivery

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Fanout
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {source designated:A} {D:Bool} {epsilon noise:ℝ} {he:0< epsilon} {hn:0< noise}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) source designated D he hn) hB}

def useBit (ω:Ω) (a:A):Bool:=decide (1/1000000 ≤ mindActivity (r.path a deadline ω) 2)

namespace Certified
variable {L:r.Regulator} {ω:Ω} (C:Certified L ω) (he1:epsilon ≤ 1/1000000000000)
include C he1

theorem reference_read (hd:designated≠source) (a:A):
    (D=true → 115/100000000< refX (ref L a ω) A640SharedReports.Fanout.readTime 2) ∧
    (D=false → refX (ref L a ω) A640SharedReports.Fanout.readTime 2<86/100000000):=by
  have htime:A640SharedReports.Fanout.deliveryTime+22/1000000=
      A640SharedReports.Fanout.readTime:=by
    norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry]
  have hdel:A640SharedReports.Fanout.deliveryTime=prepareEnd+3/1000000:=rfl
  have hc:=C.query_caps he1 hd a
  have hh:=ref_conjunction_read (ref L a ω)
    (a:=A640SharedReports.Fanout.deliveryTime) (t:=22/1000000)
    (by norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry])
    (by norm_num) (by rw [htime];exact le_rfl) (by norm_num) true D
    (fun i ↦ (le_abs_self _).trans (hc (3/1000000) ⟨by norm_num,by norm_num⟩ i))
    (fun s hs ↦ C.delivered_word he1 hd a ⟨hs.1.le,by rw [←htime];exact hs.2.le⟩)
    (by
      intro s hs i
      have hp:s∈Icc prepareEnd (prepareEnd+1/40000):=by
        rw [hdel] at hs
        constructor <;> linarith [hs.1,hs.2]
      have hb:=hc (s-prepareEnd) ⟨by linarith [hp.1],by linarith [hp.2]⟩ i
      simpa only [add_sub_cancel] using hb)
    (by
      intro s hs i j
      apply bank_retained (L:=L) a s _ i j
      rw [hdel] at hs
      constructor <;> linarith [hs.1,hs.2])
  rw [htime] at hh
  simpa only [Bool.true_and,decide_eq_true_eq] using hh.2

/-- The actual native activity, rather than a returned answer bit, decodes
the acquired conjunction. Both classes have strict printed margins. -/
theorem native_read (hd:designated≠source) (a:A):
    (D=true → 114/100000000< mindActivity (r.path a deadline ω) 2) ∧
    (D=false → mindActivity (r.path a deadline ω) 2<87/100000000) ∧
    useBit (r:=r) ω a=D:=by
  have hr:=C.reference_read he1 hd a
  have hd0:=C.error_at a (t:=A640SharedReports.Fanout.readTime)
    ⟨by norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry],le_rfl⟩
  have hc:= (norm_le_pi_norm
    (r.path a A640SharedReports.Fanout.readTime.toNNReal ω-
      refState (ref L a ω) A640SharedReports.Fanout.readTime) (.inr (.inl 2))).trans hd0
  have htt:A640SharedReports.Fanout.readTime.toNNReal=deadline:=by
    ext
    exact Real.coe_toNNReal _ (by
      norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry])
  rw [htt] at hc
  change |mindActivity (r.path a deadline ω) 2-
    refX (ref L a ω) A640SharedReports.Fanout.readTime 2| ≤ 1/200000000 at hc
  have ht:D=true → 114/100000000< mindActivity (r.path a deadline ω) 2:=by
    intro h;linarith [(abs_le.mp hc).1,hr.1 h]
  have hf:D=false → mindActivity (r.path a deadline ω) 2<87/100000000:=by
    intro h;linarith [(abs_le.mp hc).2,hr.2 h]
  refine ⟨ht,hf,?_⟩
  by_cases hD:D=true
  · have hu:useBit (r:=r) ω a=true:=by
      simp only [useBit,decide_eq_true_eq]
      linarith [ht hD]
    exact hu.trans hD.symm
  · have hD0:D=false:=Bool.eq_false_iff.mpr hD
    have hu:useBit (r:=r) ω a=false:=by
      simp only [useBit,decide_eq_false_iff_not]
      linarith [hf hD0]
    exact hu.trans hD0.symm

theorem sent_class:sentQ (r:=r) ω=D:=by
  have hh:=C.copied_private he1 source
  cases D <;> simp [sentQ,hh,privateActive,privateRight]

theorem retained_class (a:A):retainedBit (r:=r) ω a=D:=by
  rw [retainedBit_all,C.sent_class he1]

end Certified
end
end MindFormal.A640SharedReports.Source.Fanout
