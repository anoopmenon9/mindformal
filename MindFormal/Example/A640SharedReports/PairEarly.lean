import MindFormal.Example.A640SharedReports.PairTargets

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}

theorem export_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ}
    (hs:s∈Ioo prepareEnd A640SharedReports.Pair.exportEnd):
    ∃ quenched:Bool,(reference L floor a ω).input s=A640SharedReports.Pair.exportWord P Q quenched:=by
  rw [reference_input,actual_stream s.toNNReal s.toNNReal le_rfl ω]
  have hs0:0 ≤ s:=by
    have hp:0 ≤ prepareEnd:=by norm_num [prepareEnd]
    linarith [hs.1]
  rw [Real.coe_toNNReal s hs0]
  have h1:¬s<1:=by dsimp [prepareEnd] at hs;linarith [hs.1]
  have he:¬s<A640SharedReports.Pair.entry:=not_lt.mpr hs.1.le
  refine ⟨decide (A640SharedReports.Pair.quench ≤ s ∧
    A640SharedReports.Pair.qSent (actionPast s (r.records s.toNNReal ω a false).val)),?_⟩
  funext i
  simp only [A640SharedReports.Pair.stream,h1,he,hs.2,ite_false,ite_true]

theorem pre_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ}
    (hs:s∈Ioo prepareEnd (prepareEnd+1/200000)):
    (reference L floor a ω).input s=A640SharedReports.Pair.exportWord P Q false:=by
  rw [reference_input,actual_stream s.toNNReal s.toNNReal le_rfl ω]
  have hs0:0 ≤ s:=by
    have hp:0 ≤ prepareEnd:=by norm_num [prepareEnd]
    linarith [hs.1]
  rw [Real.coe_toNNReal s hs0]
  have h1:¬s<1:=by dsimp [prepareEnd] at hs;linarith [hs.1]
  have he:¬s<A640SharedReports.Pair.entry:=not_lt.mpr hs.1.le
  have hx:s<A640SharedReports.Pair.exportEnd:=by
    change s<prepareEnd+3/200000;linarith [hs.2]
  have hq:¬A640SharedReports.Pair.quench ≤ s:=not_le.mpr hs.2
  funext i
  simp only [A640SharedReports.Pair.stream,h1,he,hx,hq,false_and,decide_false,
    ite_false,ite_true]

theorem export_error (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ}
    (hs:s∈Ioo prepareEnd A640SharedReports.Pair.exportEnd) {q:Bool}
    (hu:(reference L floor a ω).input s=A640SharedReports.Pair.exportWord P Q q) (i:Fin 3):
    |(reference L floor a ω).target i s-exportTarget floor P Q q i| ≤ 1/2500:=by
  have hh:=held_target_error (reference L floor a ω) rfl
    ⟨by
      have hp:0 ≤ prepareEnd:=by norm_num [prepareEnd]
      linarith [hs.1],by
      change s ≤ (100028/100000:ℝ)
      have he:A640SharedReports.Pair.exportEnd ≤ (100028/100000:ℝ):=by
        norm_num [A640SharedReports.Pair.exportEnd,A640SharedReports.Pair.entry]
      exact hs.2.le.trans he⟩ (by norm_num : (0:ℝ) ≤ 11/1000000) _ hu
    (export_bank L floor a ω s ⟨hs.1.le,hs.2.le⟩) i
  change _ ≤ _ at hh
  change _ ≤ _
  cases floor <;> norm_num [exportTarget] at hh ⊢ <;> linarith

theorem pre_bounds (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    ∀ t∈Icc (0:ℝ) (1/200000),∀ i,
      referenceActivity 1000000 (exportTarget floor P Q false i-1/2500)
        (refX (reference L floor a ω) prepareEnd i) t ≤ refX (reference L floor a ω) (prepareEnd+t) i ∧
      refX (reference L floor a ω) (prepareEnd+t) i ≤
        referenceActivity 1000000 (exportTarget floor P Q false i+1/2500)
          (refX (reference L floor a ω) prepareEnd i) t:=by
  apply held_activity_bounds (reference L floor a ω) (by norm_num [prepareEnd]) (by norm_num)
    (by change prepareEnd+1/200000 ≤ (100028/100000:ℝ);norm_num [prepareEnd])
  intro s hs i
  exact export_error L floor a ω ⟨hs.1,by change s<prepareEnd+3/200000;linarith [hs.2]⟩
    (pre_input L floor a ω hs) i

/-- At the first microsecond q already qualifies, while every p rival
through that time is still strictly below the common .18 action bar. -/
theorem earlyA (L:r.Regulator) (a:Fin 2) (ω:Ω):
    (∀ t∈Icc (0:ℝ) (1/1000000),refX (reference L false a ω) (prepareEnd+t) 0<17/100) ∧
    29/100<refX (reference L false a ω) (prepareEnd+1/1000000) 1:=by
  have hp:=(export_target_table P Q false).2.1
  have hq:=(export_target_table P Q false).1
  constructor
  · intro t ht
    have hb:=(pre_bounds L false a ω t ⟨ht.1,ht.2.trans (by norm_num)⟩ 0).2
    have he:(1/3:ℝ) ≤ Real.exp (-1000000*t):=A617Judgment.exp_neg_one_lower.trans
      (Real.exp_le_exp.mpr (by linarith [ht.2]))
    have hu:=response_upper ((entering L false a ω).2 0).1.le (by norm_num) hp
      (by norm_num : (0:ℝ) ≤ 1/4+1/2500) ht.1 he
    linarith
  · have hb:=(pre_bounds L false a ω (1/1000000) ⟨by norm_num,by norm_num⟩ 1).1
    have he:Real.exp (-1000000*(1/1000000:ℝ)) ≤ 2/5:=by
      simpa only [Nat.cast_one,div_one,pow_one] using exp_nat_micro 1
    have hl:=response_lower (ref_activity_nonnegative (reference L false a ω) prepareEnd 1) hq
      (by norm_num : (1/2500:ℝ) ≤ 1/2-1/10000000) he (by norm_num)
    linarith

/-- The high floor retains the small p target. A true q reaches the
action bar within the first four microseconds, using the full moving bank. -/
theorem earlyB_true (L:r.Regulator) (a:Fin 2) (ω:Ω) (hQ:Q=true):
    181/1000<refX (reference L true a ω) (prepareEnd+1/250000) 1:=by
  have hq:=(export_target_table P Q false).2.2.2.2.2.2.2.2.1 hQ
  have hb:=(pre_bounds L true a ω (1/250000) ⟨by norm_num,by norm_num⟩ 1).1
  have he:Real.exp (-1000000*(1/250000:ℝ)) ≤ (2/5:ℝ)^4:=by
    convert exp_nat_micro 4 using 1
    norm_num
  have hl:=response_lower (ref_activity_nonnegative (reference L true a ω) prepareEnd 1) hq
    (by norm_num : (1/2500:ℝ) ≤ 3/16-1/10000000) he (by norm_num)
  norm_num at hl
  linarith

end
end MindFormal.A640SharedReports.Source.Pair
