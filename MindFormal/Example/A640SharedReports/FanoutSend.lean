import MindFormal.Example.A640SharedReports.FanoutPrivate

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

theorem quiet_guard (a:A) (H:ℝ≥0) (hH:H≤deadline) {t:ℝ} (ht:t∈Icc (0:ℝ) H)
    (i:Fin 3) (hx:refX (ref L a ω) t i≤361/1000000):
    (complete L).observed.nativeGuard H ω a false t i<0:=by
  by_cases hi:i=2
  · rw [native_action_guard (complete L) a false (decide (a=source)) true
      (if a=source then epsilon else epsilon/2) noise rfl H ω ht (C.physical a _) i]
    simp [hi]
  · have hh:=C.guard_error he1 a H hH ht i hi
    linarith [(abs_le.mp hh).2]

theorem quiet_cut (a:A) {t:ℝ} (ht:t∈Icc (1+1/10000:ℝ) prepareEnd) (i:Fin 3):
    (complete L).observed.nativeGuard delivery ω a false t i<0:=by
  apply C.quiet_guard he1 a delivery (by
    change A640SharedReports.Fanout.deliveryTime≤A640SharedReports.Fanout.readTime
    norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.readTime])
    ⟨by linarith [ht.1],by
      change t≤A640SharedReports.Fanout.deliveryTime
      dsimp [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry]
      dsimp [prepareEnd] at ht
      linarith [ht.2]⟩ i
  exact (quiet_before L a ω t ht i).le.trans (by norm_num)

/-- The pending event is obtained from a quiet cut in the retained blank;
its actual release includes every training event. No query clock is reset. -/
theorem first_send (a:A) (ha:privateActive source D a=true):
    ∃ k t,t∈Icc prepareEnd (prepareEnd+1/500000) ∧
      (r.records delivery ω a false).val.val k=(t,Sum.inl (privateRight source a)):=by
  let E:=complete L
  let S:=E.observed.nativeSchedule delivery ω a false
  have hHd:delivery≤deadline:=by
    change A640SharedReports.Fanout.deliveryTime≤A640SharedReports.Fanout.readTime
    norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.readTime]
  have hpa:(E.observed.member a).pause false=(1/10000:ℝ):=by
    norm_num [E,complete,BoundedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
      group,mind,withFunctions,RationalMind.toInstance,groupData,data]
  obtain ⟨k,t,ht,he,_⟩:=A617PaperConsumers.first_action_after_cut S
    (a:=1+1/10000) (d:=prepareEnd+1/500000) (by norm_num)
    (by rw [hpa];norm_num [prepareEnd])
    (by change prepareEnd+1/500000≤A640SharedReports.Fanout.deliveryTime
        norm_num [prepareEnd,A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry])
    (fun i ↦ lt_of_le_of_lt (min_le_left _ _)
      (C.quiet_cut he1 a ⟨le_rfl,by norm_num [prepareEnd]⟩ i))
    (privateRight source a) (by
      intro s hs _
      have hsH:s∈Icc (0:ℝ) delivery:=⟨by linarith [hs.1],by
        change s≤A640SharedReports.Fanout.deliveryTime
        dsimp [prepareEnd,A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry] at *
        linarith [hs.2]⟩
      constructor
      · intro i hi
        by_cases hse:s≤prepareEnd
        · exact lt_of_le_of_lt (min_le_left _ _) (C.quiet_cut he1 a ⟨hs.1,hse⟩ i)
        · apply lt_of_le_of_lt (min_le_left _ _)
          apply C.quiet_guard he1 a delivery hHd hsH i
          have hb:=(private_bounds L a ω).1 (s-prepareEnd)
            ⟨by linarith,by linarith [hs.2]⟩ i (Or.inl hi)
          simpa only [add_sub_cancel] using hb
      · intro hse
        subst s
        have hright:privateRight source a≠2:=by
          unfold privateRight;split_ifs <;> norm_num
        have hg:=C.guard_error he1 a delivery hHd hsH (privateRight source a) hright
        have hb:=(private_bounds L a ω).2 ha
        apply le_min
        · change 0≤(complete L).observed.nativeGuard delivery ω a false
            (prepareEnd+1/500000) (privateRight source a)
          linarith [(abs_le.mp hg).1]
        · change 0≤prepareEnd+1/500000-0
          norm_num [prepareEnd])
  have ht0:prepareEnd≤t:=by
    by_contra h
    have hg:=((S.search k).attained t (privateRight source a) he).2.2
    have hg':0≤E.observed.nativeGuard delivery ω a false t (privateRight source a):=
      (le_min_iff.mp hg).1
    exact (not_lt_of_ge hg') (C.quiet_cut he1 a ⟨ht.1.le,le_of_lt (lt_of_not_ge h)⟩ _)
  refine ⟨k,t,⟨ht0,ht.2⟩,?_⟩
  exact schedule_slot E.observed delivery ω a false k t _ he

/-- Every copied word is the actual first-window native mark. The inactive
source has no mark in that window, rather than a corrected answer label. -/
theorem copied_private (a:A):
    Buffer.copied A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.sendEnd
      (r.records delivery ω a false).val=
      if privateActive source D a then Sum.inl (privateRight source a) else Sum.inr ():=by
  cases hact:privateActive source D a
  · simp only [Bool.false_eq_true,ite_false]
    cases hl:Buffer.copied A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.sendEnd
        (r.records delivery ω a false).val with
    | inr u => cases u;rfl
    | inl i =>
      obtain ⟨k,hk0,hk1,hki⟩:=(Buffer.copied_iff _ (r.records delivery ω a false).property
        (actual_separated delivery ω a) (by norm_num [A640SharedReports.Fanout.sendEnd]) i).mp hl
      let t:=((r.records delivery ω a false).val.val k).1
      have hs:(r.records delivery ω a false).val.val k=(t,Sum.inl i):=by
        apply Prod.ext
        · rfl
        · exact hki
      have hg:=slot_qualified (complete L).observed delivery ω a false k t i hs
      have hb:=(private_bounds L a ω).1 (t-prepareEnd)
        ⟨by exact sub_nonneg.mpr hk0,by
          change t≤prepareEnd+1/500000 at hk1
          linarith⟩ i (Or.inr hact)
      simp only [add_sub_cancel] at hb
      exact False.elim ((not_lt_of_ge hg.2) (C.quiet_guard he1 a delivery
        (by change A640SharedReports.Fanout.deliveryTime≤A640SharedReports.Fanout.readTime
            norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.readTime]) hg.1 i hb))
  · simp only [ite_true]
    obtain ⟨k,t,ht,hs⟩:=C.first_send he1 a hact
    apply (Buffer.copied_iff _ (r.records delivery ω a false).property
      (actual_separated delivery ω a) (by norm_num [A640SharedReports.Fanout.sendEnd]) _).mpr
    refine ⟨k,?_,?_,?_⟩ <;> rw [hs]
    · exact ht.1
    · exact ht.2

end
end MindFormal.A640SharedReports.Source.Fanout.Certified
