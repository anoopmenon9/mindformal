import MindFormal.Example.A640SharedReports.FanoutRead
import MindFormal.Tools.A640SharedReports.EventCore

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Fanout
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def perturbation:ℝ:=perturbationScale (1/100000000) 100000000 100000000 deadline
def budget:ℝ:=innovationScale (1/100000000) 100000000 deadline
def amplitude (N:ℕ) (allowance:ℝ):ℝ:=budget/Real.sqrt (2*deadline*Real.log (36*N/allowance))

theorem perturbation_pos:0< perturbation:=by
  apply perturbationScale_positive (by norm_num) (by norm_num)
  change (0:ℝ)< A640SharedReports.Fanout.readTime
  norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry]

theorem original_count {A:Type} [Fintype A]:Fintype.card (A×Sources)=18*Fintype.card A:=by
  simp [Sources,Fintype.card_prod,Fintype.card_sum]
  omega

theorem amplitude_eq (N:ℕ) (allowance:ℝ):
    amplitude N allowance=gaussianScale budget deadline (18*N) allowance:=by
  unfold amplitude gaussianScale
  rw [show (36:ℝ)*N=2*(18*N) by ring]

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B:(A×Sources)→ℝ≥0→Ω→ℝ}

/-- A complete original-noise run and its one simultaneous certificate.
The actual h reads, actual sends, and retained physical slots are distinct
fields, all proved on the same event; no outcome is an input to the run. -/
structure Family (source designated:A) (D:Bool) {epsilon noise:ℝ}
    (he:0< epsilon) (hn:0< noise) (hB:BrownianFiltration μ ℱ B) (allowance:ℝ) where
  run:PrimitiveGroup.NativeContinuation (group source designated D he hn) hB
  regulator:run.Regulator
  good:Set Ω
  measurable:MeasurableSet good
  probability:1-allowance ≤ μ.real good
  reads:∀ ω∈good,∀ a,
    (D=true → 114/100000000< mindActivity (run.path a deadline ω) 2) ∧
    (D=false → mindActivity (run.path a deadline ω) 2<87/100000000) ∧
    useBit (r:=run) ω a=D
  sends:∀ ω∈good,sentQ (r:=run) ω=D
  retained:∀ ω∈good,∀ a,retainedBit (r:=run) ω a=D

/-- Any finite population with distinct source and return roles has a
derived acquired-code certificate at the printed amplitude. Preparation,
all native races and literal strict-past returns are included in the same
18N-source event. The ambient Brownian filtration and usual completeness
are stochastic ground, not a successful channel or acquired-bank premise. -/
theorem family (source designated:A) (hd:designated≠source)
    {epsilon allowance:ℝ} (he:0< epsilon) (hemax:epsilon ≤ perturbation)
    (ha:0< allowance) (ha1:allowance<1) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0< amplitude (Fintype.card A) allowance,
      Nonempty (Family source designated D he hn hB allowance):=by
  have hcard:1 ≤ Fintype.card (A×Sources):=by
    let :Nonempty A:=⟨source⟩
    exact Fintype.card_pos_iff.mpr inferInstance
  have hg:=primitiveGood_failure B hB.brownian deadline (budget:=budget)
    (by change (0:ℝ)< A640SharedReports.Fanout.readTime
        norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry])
    (innovationScale_positive (by norm_num : (0:ℝ)<1/100000000)) hcard ha ha1
  have ham:amplitude (Fintype.card A) allowance=
      gaussianScale budget deadline (Fintype.card (A×Sources)) allowance:=by
    rw [original_count,amplitude_eq]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
  have hn:0< amplitude (Fintype.card A) allowance:=by
    rw [ham];exact hg.1
  refine ⟨hn,?_⟩
  obtain ⟨r,L,_⟩:=exists_complete source designated D he hn B hB hnull
  have he1:epsilon ≤ 1/1000000000000:=hemax.trans (min_le_left _ _)
  have hp:μ.real (primitiveGood B deadline (amplitude (Fintype.card A) allowance) budget)ᶜ
       ≤ allowance:=by rw [ham];exact hg.2
  have hall:∀ᵐ ω ∂μ,ω∈primitiveGood B deadline
      (amplitude (Fintype.card A) allowance) budget →
      (∀ a,(D=true → 114/100000000< mindActivity (r.path a deadline ω) 2) ∧
        (D=false → mindActivity (r.path a deadline ω) 2<87/100000000) ∧
        useBit (r:=r) ω a=D) ∧ sentQ (r:=r) ω=D ∧
          ∀ a,retainedBit (r:=r) ω a=D:=by
    filter_upwards [certified L hemax] with ω hc hw
    have C:=hc hw
    exact ⟨C.native_read he1 hd,C.sent_class he1,C.retained_class he1⟩
  obtain ⟨good,hm,hp,hr⟩:=measurable_success_core _ _ hall hp
  exact ⟨⟨r,L,good,hm,hp,fun ω hω ↦ (hr ω hω).1,
    fun ω hω ↦ (hr ω hω).2.1,fun ω hω ↦ (hr ω hω).2.2⟩⟩

end
end MindFormal.A640SharedReports.Source.Fanout
