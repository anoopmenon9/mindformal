import MindFormal.Example.A640SharedReports.DiagnosticCore

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Diagnostic
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he hn) hB}

theorem read_time:readTime ≤ (deadline:ℝ):=by
  change readTime ≤ (100028/100000:ℝ)
  norm_num [readTime,prepareEnd]

theorem closed (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    (∀ t∈Icc (0:ℝ) (1/40000),∀ i,|refX (reference L floor a ω) (prepareEnd+t) i| ≤ 1/5) ∧
    (∀ t∈Icc (0:ℝ) (1/40000),∀ i j,|refW (reference L floor a ω) (prepareEnd+t) i j-
      refW (reference L floor a ω) prepareEnd i j| ≤ queryWriteAllowance) ∧
    (∀ t∈Icc (0:ℝ) (1/40000),∀ i j,|refW (reference L floor a ω) (prepareEnd+t) i j| ≤ 1/50000):=by
  have hx:∀ i,refX (reference L floor a ω) prepareEnd i ≤ 1/5:=
    fun i ↦ ((preparation L floor a ω).2 i).1.le.trans (by norm_num)
  have hr:∀ i,refR (reference L floor a ω) prepareEnd i ≤ 1/5:=
    fun i ↦ ((preparation L floor a ω).2 i).2.le.trans (by norm_num)
  have hu:∀ s∈Ioo prepareEnd (prepareEnd+1/40000),∀ i,(reference L floor a ω).input s i ≤ 1/10:=by
    intro s hs i
    rw [query_input L floor a ω hs.1.le]
    exact (query_word_bounds _ _ i).2
  exact ⟨query_activity _ rfl (by norm_num [prepareEnd]) read_time hx hr
      (preparation L floor a ω).1 hu,
    (query_write_closed _ rfl (by norm_num [prepareEnd]) read_time hx hr
      (preparation L floor a ω).1 hu).2,
    query_pool _ rfl (by norm_num [prepareEnd]) read_time hx hr (preparation L floor a ω).1 hu⟩

theorem bankA (L:r.Regulator) (a:Fin 2) (ω:Ω) {s:ℝ} (hs:s∈Icc prepareEnd readTime) (i j:Fin 3):
    |refW (reference L false a ω) s i j-1/100000| ≤ pairBankAllowance:=by
  have hsr:s ≤ prepareEnd+1/40000:=hs.2
  have hc:=(closed L false a ω).2.1 (s-prepareEnd) ⟨by linarith [hs.1],by linarith [hsr]⟩ i j
  simp only [add_sub_cancel] at hc
  have hh:=acquired_preparation (reference L false a ω) rfl
    (by change prepareEnd ≤ (100028/100000:ℝ);norm_num [prepareEnd])
    (fun s hs ↦ train_input L false a ω hs) (fun s hs ↦ blank_input L false a ω hs)
  have ht:=abs_sub_le (refW (reference L false a ω) s i j)
    (refW (reference L false a ω) prepareEnd i j) (1/100000)
  unfold pairBankAllowance
  linarith [hh.1 i j]

theorem readA (L:r.Regulator) (a:Fin 2) (ω:Ω):
    115/100000000<refX (reference L false a ω) readTime 2:=by
  have hh:=ref_conjunction_read (reference L false a ω) (by norm_num [prepareEnd])
    (by norm_num) read_time (by norm_num) true true
    (fun i ↦ ((preparation L false a ω).2 i).1.le.trans (by norm_num))
    (fun s hs ↦ query_input L false a ω hs.1.le)
    (by
      intro s hs i
      have hc:=(closed L false a ω).1 (s-prepareEnd)
        ⟨by linarith [hs.1],by linarith [hs.2]⟩ i
      simpa only [add_sub_cancel] using hc)
    (fun s hs i j ↦ bankA L a ω ⟨hs.1.le,hs.2.le⟩ i j)
  exact hh.2.1 rfl

theorem capsB (L:r.Regulator) (a:Fin 2) (ω:Ω):
    ∀ t∈Icc (0:ℝ) (1/40000),∀ i,|refX (reference L true a ω) (prepareEnd+t) i| ≤ 9/1000:=by
  apply ref_query_activity_cap (reference L true a ω) rfl (by norm_num [prepareEnd]) (by norm_num)
    read_time (K:=1/50000) (E:=1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ ((preparation L true a ω).2 i).1.le.trans (by norm_num))
    (by
      intro s hs i
      rw [query_input L true a ω hs.1.le]
      exact (query_word_bounds _ _ i).2)
  intro s hs i j
  have hh:=(closed L true a ω).2.2 (s-prepareEnd) ⟨by linarith [hs.1],by linarith [hs.2]⟩ i j
  simpa only [add_sub_cancel] using hh

theorem readB (L:r.Regulator) (a:Fin 2) (ω:Ω):
    refX (reference L true a ω) readTime 2<(1:ℝ)/10^12:=by
  let R:=reference L true a ω
  have hb:refX R readTime 2 ≤ referenceActivity 1000000 0 (refX R prepareEnd 2) (readTime-prepareEnd):=by
    apply (learningReference_activity_bounds R 2 (by norm_num [prepareEnd])
      (by dsimp [readTime];linarith) read_time).2
    intro s hs
    rw [ref_full_target]
    change fullTarget 12 (R.input s) (refX R s) (refW R s) 2 ≤ 0
    have hsr:s ≤ prepareEnd+1/40000:=hs.2
    have hh:fullTarget 12 (R.input s) (refX R s) (refW R s) 2=0:=by
      apply high_floor_h_zero
      · rw [query_input L true a ω hs.1.le]
        norm_num [queryWord]
      · have hh:=capsB L a ω (s-prepareEnd) ⟨by linarith [hs.1],by linarith [hsr]⟩
        simpa only [add_sub_cancel] using hh
      · have hh:=(closed L true a ω).2.2 (s-prepareEnd) ⟨by linarith [hs.1],by linarith [hsr]⟩
        intro i j
        have hi:=hh i j
        simp only [add_sub_cancel] at hi
        exact hi.trans (by norm_num)
    exact hh.le
  have he:Real.exp (-1000000*(readTime-prepareEnd)) ≤ 1:=
    Real.exp_le_one_iff.mpr (by dsimp [readTime];linarith)
  have hm:=mul_le_mul_of_nonneg_left he (ref_activity_nonnegative R prepareEnd 2)
  unfold referenceActivity at hb
  linarith [((preparation L true a ω).2 2).1]

end
end MindFormal.A640SharedReports.Source.Diagnostic
