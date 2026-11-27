import MindFormal.Example.A640SharedReports.PairBRead
import MindFormal.Tools.A640SharedReports.EventCore

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def ideal (floors:Fin 2→Bool) (P Q:Bool):Bool:=
  if floors 0 then false else P && (if floors 1 then Q else true)

theorem perturbation_pos:0<perturbation:=by
  apply perturbationScale_positive (by norm_num) (by norm_num)
  change (0:ℝ)<100028/100000
  norm_num

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ}

structure Family (floors:Fin 2→Bool) (P Q:Bool) {epsilon noise:ℝ}
    (he:0<epsilon) (hn:0<noise) (hB:BrownianFiltration μ ℱ B) where
  run:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB
  regulator:run.Regulator
  good:Set Ω
  measurable:MeasurableSet good
  probability:255/256 ≤ μ.real good
  certificate:∀ ω∈good,Certified regulator ω
  reports:∀ ω∈good,∀ a,
    sentP (r:=run) ω a=(if floors a then false else P) ∧
    sentQ (r:=run) ω a=(if floors a then Q else true)
  read:∀ ω∈good,useBit (r:=run) ω=ideal floors P Q

theorem Certified.report_table {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ}
    {he:0<epsilon} {hn:0<noise} {hB:BrownianFiltration μ ℱ B}
    {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}
    {L:r.Regulator} {ω:Ω} (C:Certified L ω) (he1:epsilon ≤ 1/1000000000000) (a:Fin 2):
    sentP (r:=r) ω a=(if floors a then false else P) ∧
    sentQ (r:=r) ω a=(if floors a then Q else true):=by
  by_cases ha:floors a=true
  · simp only [ha,ite_true]
    exact ⟨C.reportBp he1 a ha,C.reportBq he1 a ha⟩
  · have ha0:floors a=false:=Bool.eq_false_iff.mpr ha
    simp only [ha0,Bool.false_eq_true,ite_false]
    exact ⟨C.reportAp he1 a ha0,C.reportAq he1 a ha0⟩

theorem Certified.read_table {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ}
    {he:0<epsilon} {hn:0<noise} {hB:BrownianFiltration μ ℱ B}
    {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}
    {L:r.Regulator} {ω:Ω} (C:Certified L ω) (he1:epsilon ≤ 1/1000000000000):
    useBit (r:=r) ω=ideal floors P Q:=by
  by_cases ha:floors 0=true
  · rw [(C.native_readB ha).2]
    simp only [ideal,ha,ite_true]
  · have ha0:floors 0=false:=Bool.eq_false_iff.mpr ha
    rw [(C.native_readA he1 ha0).2.2,(C.report_table he1 0).1,(C.report_table he1 1).2]
    simp only [ideal,ha0,Bool.false_eq_true,ite_false]

/-- Both acquired banks, two buffered native races and the final learned
read follow from a single event in the 36 original sources. All wrong
counterfactual returns were retained when proving the state enclosure. -/
theorem family (floors:Fin 2→Bool) (P Q:Bool) {epsilon:ℝ}
    (he:0<epsilon) (hemax:epsilon ≤ perturbation) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0<amplitude,Nonempty (Family floors P Q he hn hB):=by
  have hcard:Fintype.card (Fin 2×Sources)=36:=by
    norm_num [Sources,Fintype.card_prod,Fintype.card_sum]
  have hg:=primitiveGood_failure B hB.brownian deadline (budget:=budget)
    (by change (0:ℝ)<100028/100000;norm_num)
    (innovationScale_positive (by norm_num : (0:ℝ)<1/100000000))
    (by rw [hcard];norm_num) (by norm_num : (0:ℝ)<1/256) (by norm_num : (1/256:ℝ)<1)
  rw [hcard] at hg
  have hn:0<amplitude:=hg.1
  refine ⟨hn,?_⟩
  obtain ⟨r⟩:=PrimitiveGroup.exists_native_continuation (group floors P Q he hn) hB hnull
  obtain ⟨L⟩:=r.exists_regulator hnull
  have he1:epsilon ≤ 1/1000000000000:=hemax.trans (min_le_left _ _)
  obtain ⟨good,hm,hp,hc⟩:=measurable_success_core
    (primitiveGood B deadline amplitude budget) (fun ω ↦ Certified L ω)
    (certified L hemax) hg.2
  refine ⟨⟨r,L,good,hm,by linarith, hc,?_,?_⟩⟩
  · intro ω hw a
    exact (hc ω hw).report_table he1 a
  · intro ω hw
    exact (hc ω hw).read_table he1

end
end MindFormal.A640SharedReports.Source.Pair
