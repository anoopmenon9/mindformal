import MindFormal.Example.A640SharedReports.DiagnosticQuery
import MindFormal.Tools.A640SharedReports.EventCore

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

def useBit (ω:Ω) (a:Fin 2):Bool:=decide (1/1000000 ≤ mindActivity (r.path a readTime.toNNReal ω) 2)

structure Family (he:0<epsilon) (hn:0<noise) (hB:BrownianFiltration μ ℱ B) where
  run:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he hn) hB
  regulator:run.Regulator
  good:Set Ω
  measurable:MeasurableSet good
  probability:255/256 ≤ μ.real good
  reads:∀ ω∈good,∀ a,useBit (r:=run) ω a= !(floors a)

theorem read_of_enclosure (L:r.Regulator) (ω:Ω)
    (hc:∀ a (t:HorizonTime (deadline:ℝ)),
      ‖r.path a ⟨t,t.property.1⟩ ω-(reference L (floors a) a ω).path t‖ ≤ 1/200000000):
    ∀ a,useBit (r:=r) ω a= !(floors a):=by
  intro a
  have ht:readTime∈Icc (0:ℝ) deadline:=⟨by norm_num [readTime,prepareEnd],read_time⟩
  have hh:=hc a ⟨readTime,ht⟩
  have htt:(⟨readTime,ht.1⟩:ℝ≥0)=readTime.toNNReal:=by ext;exact (Real.coe_toNNReal _ ht.1).symm
  rw [htt,←refState_at (reference L (floors a) a ω) ht] at hh
  have hcoord:|mindActivity (r.path a readTime.toNNReal ω) 2-
      refX (reference L (floors a) a ω) readTime 2| ≤ 1/200000000:=
    (norm_le_pi_norm (r.path a readTime.toNNReal ω-refState (reference L (floors a) a ω) readTime)
      (.inr (.inl 2))).trans hh
  by_cases ha:floors a=true
  · rw [ha] at hcoord
    rw [ha,Bool.not_true]
    simp only [useBit,decide_eq_false_iff_not]
    have hr:=readB L a ω
    norm_num at hr
    linarith [(abs_le.mp hcoord).2]
  · have ha0:floors a=false:=Bool.eq_false_iff.mpr ha
    rw [ha0] at hcoord
    rw [ha0,Bool.not_false]
    simp only [useBit,decide_eq_true_eq]
    linarith [(abs_le.mp hcoord).1,readA L a ω]

/-- The common diagnostic is constructed on its own world, after the same
zero-start preparation, with the pair's conservative positive 36-source
noise price. It supplies no extra record to the scored pair protocol. -/
theorem family (he:0<epsilon) (hemax:epsilon ≤ Pair.perturbation)
    (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0<Pair.amplitude,Nonempty (Family he hn hB):=by
  have hcard:Fintype.card (Fin 2×Sources)=36:=by
    norm_num [Sources,Fintype.card_prod,Fintype.card_sum]
  have hg:=primitiveGood_failure B hB.brownian deadline (budget:=Pair.budget)
    (by change (0:ℝ)<100028/100000;norm_num)
    (innovationScale_positive (by norm_num : (0:ℝ)<1/100000000))
    (by rw [hcard];norm_num) (by norm_num : (0:ℝ)<1/256) (by norm_num : (1/256:ℝ)<1)
  rw [hcard] at hg
  have hn:0<Pair.amplitude:=hg.1
  refine ⟨hn,?_⟩
  obtain ⟨r⟩:=PrimitiveGroup.exists_native_continuation (group he hn) hB hnull
  obtain ⟨L⟩:=r.exists_regulator hnull
  have hall:∀ᵐ ω ∂μ,ω∈primitiveGood B deadline Pair.amplitude Pair.budget →
      ∀ a,useBit (r:=r) ω a= !(floors a):=by
    filter_upwards [enclosure L hemax] with ω hc hw
    exact read_of_enclosure L ω (hc hw)
  obtain ⟨good,hm,hp,hc⟩:=measurable_success_core _ _ hall hg.2
  exact ⟨⟨r,L,good,hm,by linarith,hc⟩⟩

def logicalBit (F:Family he hn hB) (a:Fin 2):Bool:=
  decide (1/2<μ.real {ω | useBit (r:=F.run) ω a=true})

omit [ℱ.IsRightContinuous] in
theorem logical_bits (F:Family he hn hB):
    255/256 ≤ μ.real {ω | useBit (r:=F.run) ω 0=true} ∧
    μ.real {ω | useBit (r:=F.run) ω 1=true} ≤ 1/256 ∧
    logicalBit F 0=true ∧ logicalBit F 1=false ∧ logicalBit F 0≠logicalBit F 1:=by
  have hA:255/256 ≤ μ.real {ω | useBit (r:=F.run) ω 0=true}:=by
    apply F.probability.trans (measureReal_mono _)
    intro ω hw
    have hh:=F.reads ω hw 0
    change useBit (r:=F.run) ω 0=true
    simpa only [floors,Fin.reduceEq,decide_false,Bool.not_false] using hh
  have hB:μ.real {ω | useBit (r:=F.run) ω 1=true} ≤ 1/256:=by
    have hs:{ω | useBit (r:=F.run) ω 1=true}⊆F.goodᶜ:=by
      intro ω hω hw
      have hh:=F.reads ω hw 1
      simp only [floors,decide_true,Bool.not_true] at hh
      change useBit (r:=F.run) ω 1=true at hω
      rw [hh] at hω
      contradiction
    have hp:μ.real F.goodᶜ ≤ 1/256:=by
      rw [measureReal_compl F.measurable,probReal_univ]
      linarith [F.probability]
    exact (measureReal_mono hs).trans hp
  have ha:logicalBit F 0=true:=by
    simp only [logicalBit,decide_eq_true_eq]
    linarith
  have hb:logicalBit F 1=false:=by
    simp only [logicalBit,decide_eq_false_iff_not]
    linarith
  exact ⟨hA,hB,ha,hb,by rw [ha,hb];decide⟩

end
end MindFormal.A640SharedReports.Source.Diagnostic
