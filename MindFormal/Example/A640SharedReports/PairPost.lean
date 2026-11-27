import MindFormal.Example.A640SharedReports.PairFirst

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

/-- Quenching is a consequence of the actual q record, carried through
strict-past input; it is not supplied as a successful reporter premise. -/
theorem post_input (a:Fin 2) (ha:floors a=false) {s:ℝ}
    (hs:s∈Ioo A640SharedReports.Pair.quench A640SharedReports.Pair.exportEnd):
    (reference L false a ω).input s=A640SharedReports.Pair.exportWord P Q true:=by
  have hs0:0 ≤ s:=by
    have hp:0 ≤ A640SharedReports.Pair.quench:=by
      norm_num [A640SharedReports.Pair.quench,A640SharedReports.Pair.entry]
    linarith [hs.1]
  have hsH:s.toNNReal ≤ deadline:=by
    apply Real.toNNReal_le_iff_le_coe.mpr
    change s ≤ (100028/100000:ℝ)
    have hx:A640SharedReports.Pair.exportEnd ≤ (100028/100000:ℝ):=by
      norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
    exact hs.2.le.trans hx
  rw [reference_input,actual_stream s.toNNReal deadline hsH ω,Real.coe_toNNReal s hs0]
  have hq:A640SharedReports.Pair.qSent (actionPast s (r.records deadline ω a false).val):=by
    apply (Buffer.marked_past A640SharedReports.Pair.entry A640SharedReports.Pair.qEnd s 1 _
      (by
        change prepareEnd+1/250000< s
        have hqs:prepareEnd+1/200000< s:=hs.1
        linarith [hqs])).mpr
    exact of_decide_eq_true (C.reportAq he1 a ha)
  have h1:¬s<1:=by
    dsimp [A640SharedReports.Pair.quench,A640SharedReports.Pair.entry] at hs
    linarith [hs.1]
  have he:¬s< A640SharedReports.Pair.entry:=by
    change ¬s< prepareEnd
    have hqs:prepareEnd+1/200000< s:=hs.1
    linarith [hqs]
  funext i
  simp only [A640SharedReports.Pair.stream,h1,he,hs.2,hs.1.le,hq,and_self,decide_true,
    ite_false,ite_true]

theorem post_bounds (a:Fin 2) (ha:floors a=false):
    ∀ t∈Icc (0:ℝ) (1/100000),∀ i,
      referenceActivity 1000000 (exportTarget false P Q true i-1/2500)
        (refX (reference L false a ω) A640SharedReports.Pair.quench i) t ≤
          refX (reference L false a ω) (A640SharedReports.Pair.quench+t) i ∧
      refX (reference L false a ω) (A640SharedReports.Pair.quench+t) i ≤
        referenceActivity 1000000 (exportTarget false P Q true i+1/2500)
          (refX (reference L false a ω) A640SharedReports.Pair.quench i) t:=by
  apply held_activity_bounds (reference L false a ω)
    (by norm_num [A640SharedReports.Pair.quench,A640SharedReports.Pair.entry]) (by norm_num)
    (by change prepareEnd+1/200000+1/100000 ≤ (100028/100000:ℝ);norm_num [prepareEnd])
  intro s hs i
  have hs':s∈Ioo A640SharedReports.Pair.quench A640SharedReports.Pair.exportEnd:=by
    constructor
    · exact hs.1
    · change s< prepareEnd+3/200000
      have hxs:s< prepareEnd+1/200000+1/100000:=hs.2
      linarith
  exact export_error L false a ω ⟨by
      have hqs:prepareEnd+1/200000< s:=hs'.1
      linarith [hqs],hs'.2⟩ (C.post_input he1 a ha hs') i

/-- At the retained release, five microseconds of actual quench separate
q from the bar and raise a true p above .49. -/
theorem post_separation (a:Fin 2) (ha:floors a=false) {t:ℝ}
    (ht:t∈Icc (1/200000:ℝ) (1/100000)):
    refX (reference L false a ω) (A640SharedReports.Pair.quench+t) 1<7/1000 ∧
    (P=true → 49/100< refX (reference L false a ω) (A640SharedReports.Pair.quench+t) 0):=by
  have hb:=C.post_bounds he1 a ha t ⟨by linarith [ht.1],ht.2⟩
  have he:=exp_five_micro ht.1
  constructor
  · have hq:=(export_target_table P Q true).2.2.2.2.2.1
    have hx:refX (reference L false a ω) A640SharedReports.Pair.quench 1 ≤ 751/1000:=by
      exact (export_caps L a ω).1 (1/200000) ⟨by norm_num,by norm_num⟩
    have h:= (hb 1).2
    rw [hq] at h
    have hm:=mul_le_mul hx he (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 751/1000)
    have hp:=Real.exp_pos (-1000000*t)
    unfold referenceActivity at h
    nlinarith
  · intro hP
    have hp:=(export_target_table P Q true).2.2.2.2.1 hP
    have hl:=response_lower (ref_activity_nonnegative (reference L false a ω)
      A640SharedReports.Pair.quench 0) hp
      (by norm_num : (1/2500:ℝ) ≤ 1/2-1/10000000) he (by norm_num)
    linarith [(hb 0).1]

end
end MindFormal.A640SharedReports.Source.Pair.Certified
