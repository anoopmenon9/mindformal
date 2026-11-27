import MindFormal.Example.A640SharedReports.FanoutSend
import MindFormal.Run.A640SharedReports.BufferStable
import MindFormal.Example.A640SharedReports.QueryEnclosure
import MindFormal.Example.A640SharedReports.QueryCaps

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Fanout.Certified
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {source designated:A} {D:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) source designated D he hn) hB}
  {L:r.Regulator} {ω:Ω} (C:Certified L ω) (he1:epsilon≤1/1000000000000)
include C he1

theorem future_copy (a:A) {t:ℝ} (ht:t∈Icc A640SharedReports.Fanout.deliveryTime
    A640SharedReports.Fanout.readTime):
    Buffer.copied A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.sendEnd
      (actionPast t.toNNReal (r.records deadline ω a false).val)=
      if privateActive source D a then Sum.inl (privateRight source a) else Sum.inr ():=by
  have ht0:0≤t:=by
    have hp:0≤A640SharedReports.Fanout.deliveryTime:=by
      norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry]
    exact hp.trans ht.1
  have hwidth:A640SharedReports.Fanout.sendEnd-A640SharedReports.Fanout.queryEntry<(1/10000:ℝ):=by
    norm_num [A640SharedReports.Fanout.sendEnd]
  rw [Buffer.copied_past_eq _ (r.records deadline ω a false).property
    (actual_separated deadline ω a) hwidth (by
      rw [Real.coe_toNNReal t ht0]
      dsimp [A640SharedReports.Fanout.sendEnd,A640SharedReports.Fanout.deliveryTime] at *
      linarith [ht.1])]
  have hH:delivery≤deadline:=by
    change A640SharedReports.Fanout.deliveryTime≤A640SharedReports.Fanout.readTime
    norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.readTime]
  have hb:=Buffer.copied_horizon (complete L).observed hH ω a
    (entry:=A640SharedReports.Fanout.queryEntry) (deadline:=A640SharedReports.Fanout.sendEnd)
    (by change A640SharedReports.Fanout.sendEnd<A640SharedReports.Fanout.deliveryTime
        norm_num [A640SharedReports.Fanout.sendEnd,A640SharedReports.Fanout.deliveryTime])
    (by
      change A640SharedReports.Fanout.sendEnd-A640SharedReports.Fanout.queryEntry<
        ((group (μ:=μ) (ℱ:=ℱ) source designated D he hn).member a).pause false
      norm_num [group,mind,withFunctions,RationalMind.toInstance,groupData,data,
        A640SharedReports.Fanout.sendEnd])
  change Buffer.copied _ _ (r.records delivery ω a false).val =
    Buffer.copied _ _ (r.records deadline ω a false).val at hb
  rw [←hb]
  exact C.copied_private he1 a

/-- The returned word is derived from strict-past native marks. The source
receives p from the designated recipient, and recipients receive the
source's q or its actual empty word. No h input is supplied. -/
theorem delivered_word (hd:designated≠source) (a:A) {t:ℝ}
    (ht:t∈Icc A640SharedReports.Fanout.deliveryTime A640SharedReports.Fanout.readTime):
    (ref L a ω).input t=queryWord true D:=by
  have ht0:0≤t:=by
    have hp:0≤A640SharedReports.Fanout.deliveryTime:=by
      norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry]
    exact hp.trans ht.1
  have htH:t.toNNReal≤deadline:=Real.toNNReal_le_iff_le_coe.mpr ht.2
  rw [ref_input,actual_stream t.toNNReal deadline htH ω]
  have ht1:¬t<1:=by
    dsimp [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry] at ht
    linarith [ht.1]
  have hte:¬t<A640SharedReports.Fanout.queryEntry:=by
    dsimp [A640SharedReports.Fanout.deliveryTime] at ht
    linarith [ht.1]
  funext i
  rw [Real.coe_toNNReal t ht0]
  simp only [A640SharedReports.Fanout.stream,ht1,hte,ite_false,ht.1,ite_true]
  have hf:=C.future_copy he1 (A640SharedReports.Fanout.incoming source designated a) ht
  rw [Real.coe_toNNReal t ht0] at hf
  rw [hf]
  by_cases ha:a=source <;> cases D <;> fin_cases i <;>
    norm_num [A640SharedReports.Fanout.cue,A640SharedReports.Fanout.incoming,
      A640SharedReports.Fanout.wordInput,privateRight,privateActive,queryWord,ha,hd]

theorem whole_query_input (hd:designated≠source) (a:A):
    ∀ s∈Ioo prepareEnd (prepareEnd+1/40000),∀ i,(ref L a ω).input s i≤1/10:=by
  intro s hs i
  by_cases hdel:A640SharedReports.Fanout.deliveryTime ≤ s
  · have hsr:s≤A640SharedReports.Fanout.readTime:=by
      simpa [prepareEnd,A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry]
        using hs.2.le
    rw [C.delivered_word he1 hd a ⟨hdel,hsr⟩]
    exact (query_word_bounds true D i).2
  · rw [ref_input,actual_stream s.toNNReal s.toNNReal le_rfl ω]
    have hs0:0≤ s:=by
      have hp:0≤prepareEnd:=by norm_num [prepareEnd]
      exact hp.trans hs.1.le
    rw [Real.coe_toNNReal s hs0]
    have hs1:¬s<1:=by dsimp [prepareEnd] at hs;linarith [hs.1]
    have hse:¬s<A640SharedReports.Fanout.queryEntry:=not_lt.mpr hs.1.le
    simp only [A640SharedReports.Fanout.stream,hs1,hse,hdel,ite_false,add_zero]
    exact (A640SharedReports.Fanout.cue_bounds source D a i).2

/-- All query activities, including the carried state at delivery, obey
the derived full-pool cap after actual message identification. -/
theorem query_caps (hd:designated≠source) (a:A):
    ∀ t∈Icc (0:ℝ) (1/40000),∀ i,|refX (ref L a ω) (prepareEnd+t) i|≤1/5:=by
  apply query_activity (ref L a ω) rfl (by norm_num [prepareEnd])
    (by change prepareEnd+1/40000≤A640SharedReports.Fanout.readTime
        norm_num [prepareEnd,A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry])
    (fun i ↦ ((preparation L a ω).2 i).1.le.trans (by norm_num))
    (fun i ↦ ((preparation L a ω).2 i).2.le.trans (by norm_num))
    (entering_bank L a ω) (C.whole_query_input he1 hd a)

omit C he1 in
theorem bank_retained (a:A):∀ s∈Icc prepareEnd (prepareEnd+1/40000),∀ i j,
    |refW (ref L a ω) s i j-1/100000|≤pairBankAllowance:=by
  intro s hs i j
  have hd:=query_bank L a ω (s-prepareEnd) ⟨by linarith [hs.1],by linarith [hs.2]⟩ i j
  simp only [add_sub_cancel] at hd
  have hh:=abs_add_le (refW (ref L a ω) s i j-refW (ref L a ω) prepareEnd i j)
    (refW (ref L a ω) prepareEnd i j-1/100000)
  rw [sub_add_sub_cancel] at hh
  have hp:=(preparation L a ω).1 i j
  norm_num [pairBankAllowance,queryWriteAllowance,stageWriteAllowance] at hd ⊢
  linarith

end
end MindFormal.A640SharedReports.Source.Fanout.Certified
