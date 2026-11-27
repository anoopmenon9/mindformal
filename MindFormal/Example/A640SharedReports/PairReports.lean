import MindFormal.Example.A640SharedReports.PairPost
import MindFormal.Run.NativeWindow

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
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0< epsilon} {hn:0< noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}
  {L:r.Regulator} {ω:Ω} (C:Certified L ω) (he1:epsilon ≤ 1/1000000000000)
include C he1

omit C he1 in
theorem export_time {t:ℝ} (ht:t∈Icc prepareEnd A640SharedReports.Pair.exportEnd):
    t∈Icc (0:ℝ) deadline:=by
  constructor
  · have hp:0 ≤ prepareEnd:=by norm_num [prepareEnd]
    linarith [ht.1]
  · change t ≤ (100028/100000:ℝ)
    have hx:A640SharedReports.Pair.exportEnd ≤ (100028/100000:ℝ):=by
      norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
    exact ht.2.trans hx

/-- The second event uses the release produced by the first actual q
mark, including its native pause. No clock or pending event is reset. -/
theorem secondAp (a:Fin 2) (ha:floors a=false) (hP:P=true):
    ∃ k t,t∈Icc prepareEnd A640SharedReports.Pair.exportEnd ∧
      (((complete L).observed.nativeSchedule deadline ω a false).search k).event=some (t,0):=by
  let S:=(complete L).observed.nativeSchedule deadline ω a false
  obtain ⟨k,t,ht,hevent⟩:=C.firstAq he1 a ha
  let u:=t+1/100000
  have hu:u∈Icc (prepareEnd+1/100000) (prepareEnd+11/1000000):=by
    dsimp [u];constructor <;> linarith [ht.1,ht.2]
  have huE:u∈Icc prepareEnd A640SharedReports.Pair.exportEnd:=by
    constructor
    · linarith [hu.1]
    · change u ≤ prepareEnd+3/200000
      linarith [hu.2]
  have hp:((complete L).observed.member a).pause false=(1/100000:ℝ):=by
    norm_num [complete,BoundedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
      group,mind,withFunctions,RationalMind.toInstance,groupData,data]
  have hr:S.release (k+1)=u:=by rw [S.next_release k t 1 hevent,hp]
  have hs:=C.post_separation he1 a ha (t:=u-A640SharedReports.Pair.quench) (by
    change (1/200000:ℝ) ≤ u-(prepareEnd+1/200000) ∧
      u-(prepareEnd+1/200000) ≤ 1/100000
    constructor <;> linarith [hu.1,hu.2])
  simp only [add_sub_cancel] at hs
  obtain ⟨i,hi,hei⟩:=native_release_in_set (S.search (k+1)) ({0}:Set (Fin 3))
    (by rw [hr];exact (export_time huE).2)
    (by
      refine ⟨0,by simp,?_⟩
      rw [hr]
      apply le_min
      · exact C.guard_positive he1 a false ha (export_time huE) 0 (by norm_num)
          ((by norm_num : (181/1000:ℝ) ≤ 49/100).trans (hs.2 hP).le)
      · change (0:ℝ) ≤ u-0
        simpa only [sub_zero] using (export_time huE).1)
    (by
      intro i hi
      rw [hr]
      apply lt_of_le_of_lt (min_le_left _ _)
      have hi0:i≠0:=by simpa only [mem_singleton_iff] using hi
      fin_cases i
      · exact False.elim (hi0 rfl)
      · exact C.guard_negative he1 a false ha (export_time huE) 1
          (hs.1.le.trans (by norm_num))
      · exact C.guard_h (export_time huE) a)
  have hi0:i=0:=by simpa only [mem_singleton_iff] using hi
  subst i
  exact ⟨k+1,u,huE,hei.trans (congrArg (fun z:ℝ ↦ some (z,(0:Fin 3))) hr)⟩

theorem absent_p (a:Fin 2) (floor:Bool) (hf:floors a=floor)
    (cap:∀ t∈Icc prepareEnd A640SharedReports.Pair.exportEnd,
      refX (reference L floor a ω) t 0 ≤ 179/1000):
    sentP (r:=r) ω a=false:=by
  simp only [sentP,decide_eq_false_iff_not,A640SharedReports.Pair.pSent,Buffer.marked]
  rintro ⟨k,hk0,hk1,hki⟩
  let t:=((r.records deadline ω a false).val.val k).1
  have hslot:(r.records deadline ω a false).val.val k=(t,Sum.inl 0):=by
    apply Prod.ext
    · rfl
    · exact hki
  have hg:=slot_qualified (complete L).observed deadline ω a false k t 0 hslot
  exact (not_lt_of_ge hg.2) (C.guard_negative he1 a floor hf hg.1 0 (cap t ⟨hk0,hk1⟩))

theorem reportAp (a:Fin 2) (ha:floors a=false):sentP (r:=r) ω a=P:=by
  by_cases hP:P=true
  · obtain ⟨k,t,ht,hev⟩:=C.secondAp he1 a ha hP
    have hs:=schedule_slot (complete L).observed deadline ω a false k t 0 hev
    change (r.records deadline ω a false).val.val k=(t,Sum.inl 0) at hs
    have hh:sentP (r:=r) ω a=true:=by
      simp only [sentP,decide_eq_true_eq,A640SharedReports.Pair.pSent,Buffer.marked]
      refine ⟨k,?_,?_,?_⟩ <;> rw [hs]
      · exact ht.1
      · exact ht.2
    exact hh.trans hP.symm
  · have hP0:P=false:=Bool.eq_false_iff.mpr hP
    have hh:sentP (r:=r) ω a=false:=by
      apply C.absent_p he1 a false ha
      intro t ht
      have hb:=(export_caps L a ω).2.1 hP0 (t-prepareEnd)
        ⟨sub_nonneg.mpr ht.1,by
          have htE:t ≤ prepareEnd+3/200000:=ht.2
          linarith⟩
      simp only [add_sub_cancel] at hb
      exact hb.trans (by norm_num)
    exact hh.trans hP0.symm

theorem reportBp (a:Fin 2) (ha:floors a=true):sentP (r:=r) ω a=false:=by
  apply C.absent_p he1 a true ha
  intro t ht
  have hb:=(export_caps L a ω).2.2.1 (t-prepareEnd)
    ⟨sub_nonneg.mpr ht.1,by
          have htE:t ≤ prepareEnd+3/200000:=ht.2
          linarith⟩
  simp only [add_sub_cancel] at hb
  exact hb.trans (by norm_num)

end
end MindFormal.A640SharedReports.Source.Pair.Certified
