import MindFormal.Example.A640SharedReports.PairCertified

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair.Certified
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}
  {L:r.Regulator} {ω:Ω} (C:Certified L ω) (he1:epsilon ≤ 1/1000000000000)
include C he1

theorem pending_window (a:Fin 2) {d:ℝ} (hd:prepareEnd ≤ d)
    (hdx:d ≤ A640SharedReports.Pair.exportEnd) (right:Fin 3)
    (rivals:∀ t∈Icc prepareEnd d,∀ i,i≠right →
      (complete L).observed.nativeGuard deadline ω a false t i<0)
    (ready:0 ≤ (complete L).observed.nativeGuard deadline ω a false d right):
    ∃ k t,t∈Icc prepareEnd d ∧
      (((complete L).observed.nativeSchedule deadline ω a false).search k).event=some (t,right):=by
  apply first_window (complete L).observed deadline ω a
    (cut:=prepareEnd-1/100000) (by norm_num [prepareEnd]) (by norm_num) hd
    (by
      change d ≤ (100028/100000:ℝ)
      have hx:A640SharedReports.Pair.exportEnd ≤ (100028/100000:ℝ):=by
        norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
      exact hdx.trans hx)
    (by
      have hp:((complete L).observed.member a).pause false=(1/100000:ℝ):=by
        norm_num [complete,BoundedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
          group,mind,withFunctions,RationalMind.toInstance,groupData,data]
      rw [hp]
      linarith)
    (by
      change (0:ℝ) ≤ d
      have hp:0 ≤ prepareEnd:=by norm_num [prepareEnd]
      linarith)
    (fun t ht i ↦ C.quiet_cut he1 a ⟨by
      dsimp [prepareEnd] at ht
      linarith [ht.1],ht.2⟩ i) right rivals ready

theorem firstAq (a:Fin 2) (ha:floors a=false):
    ∃ k t,t∈Icc prepareEnd (prepareEnd+1/1000000) ∧
      (((complete L).observed.nativeSchedule deadline ω a false).search k).event=some (t,1):=by
  apply C.pending_window he1 a (by norm_num) (by
    change prepareEnd+1/1000000 ≤ prepareEnd+3/200000;norm_num) 1
  · intro t ht i hi
    have htH:t∈Icc (0:ℝ) deadline:=⟨by
      have hp:0 ≤ prepareEnd:=by norm_num [prepareEnd]
      linarith [ht.1],by change t ≤ (100028/100000:ℝ);dsimp [prepareEnd] at ht;linarith [ht.2]⟩
    fin_cases i
    · apply C.guard_negative he1 a false ha htH 0
      have hh:=(earlyA L a ω).1 (t-prepareEnd) ⟨by linarith [ht.1],by linarith [ht.2]⟩
      simp only [add_sub_cancel] at hh
      linarith
    · exact False.elim (hi rfl)
    · exact C.guard_h htH a
  · apply C.guard_positive he1 a false ha
      ⟨by norm_num [prepareEnd],by change prepareEnd+1/1000000 ≤ (100028/100000:ℝ);norm_num [prepareEnd]⟩
      1 (by norm_num)
    exact (by norm_num : (181/1000:ℝ) ≤ 29/100).trans (earlyA L a ω).2.le

theorem firstBq (a:Fin 2) (ha:floors a=true) (hQ:Q=true):
    ∃ k t,t∈Icc prepareEnd (prepareEnd+1/250000) ∧
      (((complete L).observed.nativeSchedule deadline ω a false).search k).event=some (t,1):=by
  apply C.pending_window he1 a (by norm_num) (by
    change prepareEnd+1/250000 ≤ prepareEnd+3/200000;norm_num) 1
  · intro t ht i hi
    have htH:t∈Icc (0:ℝ) deadline:=⟨by
      have hp:0 ≤ prepareEnd:=by norm_num [prepareEnd]
      linarith [ht.1],by change t ≤ (100028/100000:ℝ);dsimp [prepareEnd] at ht;linarith [ht.2]⟩
    fin_cases i
    · apply C.guard_negative he1 a true ha htH 0
      have hh:=(export_caps L a ω).2.2.1 (t-prepareEnd)
        ⟨by linarith [ht.1],by linarith [ht.2]⟩
      simp only [add_sub_cancel] at hh
      linarith
    · exact False.elim (hi rfl)
    · exact C.guard_h htH a
  · apply C.guard_positive he1 a true ha
      ⟨by norm_num [prepareEnd],by change prepareEnd+1/250000 ≤ (100028/100000:ℝ);norm_num [prepareEnd]⟩
      1 (by norm_num) (earlyB_true L a ω hQ).le

theorem reportAq (a:Fin 2) (ha:floors a=false):sentQ (r:=r) ω a=true:=by
  obtain ⟨k,t,ht,he⟩:=C.firstAq he1 a ha
  have hs:=schedule_slot (complete L).observed deadline ω a false k t 1 he
  change (r.records deadline ω a false).val.val k=(t,Sum.inl 1) at hs
  simp only [sentQ,decide_eq_true_eq,A640SharedReports.Pair.qSent,Buffer.marked]
  refine ⟨k,?_,?_,?_⟩ <;> rw [hs]
  · exact ht.1
  · change t ≤ prepareEnd+1/250000
    linarith [ht.2]

theorem reportBq (a:Fin 2) (ha:floors a=true):sentQ (r:=r) ω a=Q:=by
  by_cases hQ:Q=true
  · have hs:sentQ (r:=r) ω a=true:=by
      obtain ⟨k,t,ht,he⟩:=C.firstBq he1 a ha hQ
      have hs:=schedule_slot (complete L).observed deadline ω a false k t 1 he
      change (r.records deadline ω a false).val.val k=(t,Sum.inl 1) at hs
      simp only [sentQ,decide_eq_true_eq,A640SharedReports.Pair.qSent,Buffer.marked]
      refine ⟨k,?_,?_,?_⟩ <;> rw [hs]
      · exact ht.1
      · exact ht.2
    exact hs.trans hQ.symm
  · have hQ0:Q=false:=Bool.eq_false_iff.mpr hQ
    have hs:sentQ (r:=r) ω a=false:=by
      simp only [sentQ,decide_eq_false_iff_not,A640SharedReports.Pair.qSent,Buffer.marked]
      rintro ⟨k,hk0,hk1,hki⟩
      let t:=((r.records deadline ω a false).val.val k).1
      have hs:(r.records deadline ω a false).val.val k=(t,Sum.inl 1):=by
        apply Prod.ext
        · rfl
        · exact hki
      have hg:=slot_qualified (complete L).observed deadline ω a false k t 1 hs
      have hh:=(export_caps L a ω).2.2.2 hQ0 (t-prepareEnd)
        ⟨by exact sub_nonneg.mpr hk0,by
          change t ≤ prepareEnd+1/250000 at hk1
          linarith⟩
      simp only [add_sub_cancel] at hh
      have hn:=C.guard_negative he1 a true ha hg.1 1 (hh.trans (by norm_num))
      exact (not_lt_of_ge hg.2) hn
    exact hs.trans hQ0.symm

end
end MindFormal.A640SharedReports.Source.Pair.Certified
