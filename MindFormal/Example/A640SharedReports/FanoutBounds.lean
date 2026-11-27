import MindFormal.Example.A640SharedReports.RetainedFanout
import MindFormal.Example.A640SharedReports.NativeEnclosure
import MindFormal.Example.A640SharedReports.Preparation
import MindFormal.Example.A640SharedReports.HeldStage

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Fanout
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {source designated:A} {D:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) source designated D he hn) hB}

theorem raw_bound (t:ℝ≥0) (ω:Ω) (a:A) (i:Fin 3):r.rawInput t ω a i≤1/5:=by
  rw [actual_stream t t le_rfl ω]
  exact (A640SharedReports.Fanout.stream_bounds source designated D t _ a i).2

variable [ℱ.IsRightContinuous]

def ref (L:r.Regulator) (a:A) (ω:Ω):LearningReference (comparisonData false) deadline:=
  actualReference (complete L) (fun t ω a i ↦ (raw_bound t ω a i).trans (by norm_num))
    false deadline a ω

theorem ref_start (L:r.Regulator) (a:A) (ω:Ω):(ref L a ω).start.val=0:=rfl
theorem ref_input (L:r.Regulator) (a:A) (ω:Ω) (t:ℝ):
    (ref L a ω).input t=r.rawInput t.toNNReal ω a:=rfl

theorem training_input (L:r.Regulator) (a:A) (ω:Ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    (ref L a ω).input t=fun _ ↦ teachingInput:=by
  rw [ref_input,actual_stream t.toNNReal t.toNNReal le_rfl ω]
  funext i
  rw [Real.coe_toNNReal t ht.1.le]
  simp only [A640SharedReports.Fanout.stream,ite_eq_left ht.2]

theorem blank_input (L:r.Regulator) (a:A) (ω:Ω) {t:ℝ} (ht:t∈Ioo (1:ℝ) prepareEnd):
    (ref L a ω).input t=0:=by
  rw [ref_input,actual_stream t.toNNReal t.toNNReal le_rfl ω]
  funext i
  rw [Real.coe_toNNReal t (by linarith [ht.1])]
  have ht1:¬t<1:=by linarith [ht.1]
  have hte:t<A640SharedReports.Fanout.queryEntry:=ht.2
  simp only [A640SharedReports.Fanout.stream,ht1,ite_false,hte,ite_true,Pi.zero_apply]

/-- Every member's bank is acquired along the actual teaching and blank
input. This conclusion is independent of all future report successes. -/
theorem preparation (L:r.Regulator) (a:A) (ω:Ω):
    (∀ i j,|refW (ref L a ω) prepareEnd i j-1/100000|≤6/1000000000) ∧
    (∀ i,refX (ref L a ω) prepareEnd i<(1:ℝ)/10^12 ∧
      refR (ref L a ω) prepareEnd i<(1:ℝ)/10^12):=
  acquired_preparation (ref L a ω) rfl (by
    change prepareEnd≤A640SharedReports.Fanout.readTime
    norm_num [prepareEnd,A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry])
    (fun t ht ↦ training_input L a ω ht) (fun t ht ↦ blank_input L a ω ht)

theorem entering_bank (L:r.Regulator) (a:A) (ω:Ω) (i j:Fin 3):
    |refW (ref L a ω) prepareEnd i j|≤11/1000000:=by
  have hh:=abs_add_le (refW (ref L a ω) prepareEnd i j-1/100000) (1/100000:ℝ)
  rw [sub_add_cancel] at hh
  norm_num at hh
  linarith [(preparation L a ω).1 i j]

/-- Even a duplicate or wrong copied word pays its full II write. This
prior bank bound therefore does not depend on the event to be proved. -/
theorem query_bank (L:r.Regulator) (a:A) (ω:Ω):
    ∀ t∈Icc (0:ℝ) (1/40000),∀ i j,
      |refW (ref L a ω) (prepareEnd+t) i j-refW (ref L a ω) prepareEnd i j|
        ≤ stageWriteAllowance (1/40000) (1/5):=by
  exact (short_write_closed (ref L a ω) rfl (by norm_num [prepareEnd]) (by norm_num)
    (by change prepareEnd+1/40000≤A640SharedReports.Fanout.readTime
        norm_num [prepareEnd,A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry]) (by norm_num)
    (by norm_num [stageWriteAllowance]) (entering_bank L a ω)
    (fun _ _ i ↦ raw_bound _ ω a i)).2

theorem query_bank_cap (L:r.Regulator) (a:A) (ω:Ω):
    ∀ s∈Icc prepareEnd (prepareEnd+1/40000),∀ i j,
      |refW (ref L a ω) s i j|≤3/100000:=by
  intro s hs i j
  have hd:=query_bank L a ω (s-prepareEnd) ⟨by linarith [hs.1],by linarith [hs.2]⟩ i j
  simp only [add_sub_cancel] at hd
  have hh:=abs_add_le (refW (ref L a ω) s i j-refW (ref L a ω) prepareEnd i j)
    (refW (ref L a ω) prepareEnd i j)
  rw [sub_add_cancel] at hh
  norm_num [stageWriteAllowance] at hd
  linarith [entering_bank L a ω i j]

theorem ordinary (L:r.Regulator) (a:A):OrdinaryFloor (complete L) a:=by
  constructor
  · intro i;rfl
  · intro c hc
    change (if mindFloor c then some 0 else none)=none
    rw [hc];rfl
  · intro c;rfl

/-- One native full-state event, with the prescribed 10^8 constants,
retains every old clock, trace, value and focus pulse. -/
theorem enclosure (L:r.Regulator)
    (hemax:epsilon≤perturbationScale (1/100000000) 100000000 100000000 deadline):
    ∀ᵐ ω ∂μ,ω∈primitiveGood B deadline noise
      (innovationScale (1/100000000) 100000000 deadline) →
      ∀ a (t:HorizonTime (deadline:ℝ)),
        ‖r.path a ⟨t,t.property.1⟩ ω-(ref L a ω).path t‖≤1/200000000:=by
  apply native_enclosure (complete L)
    (fun t ω a i ↦ (raw_bound t ω a i).trans (by norm_num)) deadline
    (by change (0:ℝ)<A640SharedReports.Fanout.readTime
        norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry])
    (by change A640SharedReports.Fanout.readTime≤2
        norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry])
    (fun _ ↦ false) (fun a ↦ decide (a=source)) (fun _ ↦ true)
    (fun a ↦ if a=source then epsilon else epsilon/2) noise 100000000 (by norm_num)
    (fun a ↦ by split_ifs <;> positivity)
    (fun a ↦ by split_ifs <;> linarith)
    (fun _ ↦ rfl) (ordinary L)
  filter_upwards [r.initial] with ω h a
  exact h a

end
end MindFormal.A640SharedReports.Source.Fanout
