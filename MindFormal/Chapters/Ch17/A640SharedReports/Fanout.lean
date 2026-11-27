import MindTag
import MindFormal.Example.A640SharedReports.FanoutFamily
import MindFormal.Run.A640SharedReports.Teaching
import MindFormal.Run.A640SharedReports.LabelBuffer

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Fanout
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def sourceN {N:ℕ} (hN:2 ≤ N):Fin N:=⟨0,by omega⟩
def designatedN {N:ℕ} (hN:2 ≤ N):Fin N:=⟨1,by omega⟩

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]

/-- KM1 shared-bit family. P: any finite N at least two, either fresh
class, original Brownian filtration and its usual completeness. H: only
the stated ground. Steps: none. C: a positive perturbation interval and
the printed positive 18N-source amplitude construct a full native run,
an internally acquired bank and one measurable event of probability at
least 1-allowance on which every actual learned h read equals the class,
with both strict margins. Family records the actual sends and retained
slots separately. All parent mechanisms and release clocks remain live. -/
@[clause "19.28" 67]
theorem result_fanout_L642 {N:ℕ} (hN:2 ≤ N) (D:Bool)
    (B:(Fin N×Sources)→ℝ≥0→Ω→ℝ) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s)
    {allowance:ℝ} (ha:0<allowance) (ha1:allowance<1):
    0<perturbation ∧ Fintype.card (Fin N×Sources)=18*N ∧
    ∀ (epsilon:ℝ) (he:0<epsilon),epsilon ≤ perturbation →
      ∃ hn:0<amplitude N allowance,
        Nonempty (Family (sourceN hN) (designatedN hN) D he hn hB allowance):=by
  refine ⟨perturbation_pos,original_source_count N,?_⟩
  intro epsilon he hm
  simpa only [Fintype.card_fin] using family (D:=D) (sourceN hN) (designatedN hN)
    (by intro h;have hh:=congrArg Fin.val h;norm_num [designatedN,sourceN] at hh)
    he hm ha ha1 hB hnull

/-- KM1 shared-bit family. P: any finite N at least two, either fresh
class, original Brownian filtration and its usual completeness. H: only
the stated ground. Steps: none. C: a positive perturbation interval and
the printed positive 18N-source amplitude construct a full native run,
an internally acquired bank and one measurable event of probability at
least 1-allowance on which every actual learned h read equals the class,
with both strict margins. Family records the actual sends and retained
slots separately. All parent mechanisms and release clocks remain live. -/
@[clause "19.28" 66]
theorem result_fanout_L642_clause_66 {N:ℕ} (hN:2 ≤ N) (D:Bool)
    (B:(Fin N×Sources)→ℝ≥0→Ω→ℝ) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s)
    {allowance:ℝ} (ha:0<allowance) (ha1:allowance<1):
    0<perturbation ∧ Fintype.card (Fin N×Sources)=18*N ∧
    ∀ (epsilon:ℝ) (he:0<epsilon),epsilon ≤ perturbation →
      ∃ hn:0<amplitude N allowance,
        Nonempty (Family (sourceN hN) (designatedN hN) D he hn hB allowance):=by
  refine ⟨perturbation_pos,original_source_count N,?_⟩
  intro epsilon he hm
  simpa only [Fintype.card_fin] using family (D:=D) (sourceN hN) (designatedN hN)
    (by intro h;have hh:=congrArg Fin.val h;norm_num [designatedN,sourceN] at hh)
    he hm ha ha1 hB hnull

variable {A:Type} [Fintype A] {source designated:A} {D:Bool}
  {epsilon noise allowance:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}

/-- The delivery vector is the actual instance's primary delivery, at
the actual received input. It is carried in its physical units. -/
def primaryCharge (F:Family source designated D he hn hB allowance) (ω:Ω) (a:A) (b:Fin 2):ℝ:=
  ∫ t in (0:ℝ)..(deadline:ℝ),((group (μ:=μ) (ℱ:=ℱ) source designated D he hn).member a).delivery
    (fun i ↦ F.run.rawInput t.toNNReal ω a i.val) b

def focusExposure (F:Family source designated D he hn hB allowance) (ω:Ω) (a:A):ℝ:=
  ∫ t in (0:ℝ)..(deadline:ℝ),∑ i:Fin 3,F.run.rawMode t.toNNReal ω a i

def writeWork (F:Family source designated D he hn hB allowance) (ω:Ω) (a:A):ℝ:=
  ∫ t in (0:ℝ)..(deadline:ℝ),∑ i:Fin 3,∑ j:Fin 3,
    |writer (complete F.regulator) a ω t.toNNReal (.inl (i,j))|

/-- KM1 accounting is on the very run whose reads were proved: N units
of simultaneous exposure, at most N actual query sends, N directed slots,
at most N copied nonempty words and constant elapsed time. The displayed
primary vector, live focus exposure and full II write work are retained
as separate actual charges; no task-unit or utility identification is made. -/
theorem family_accounting (F:Family source designated D he hn hB allowance) (ω:Ω):
    (∑ _ : A,(1:ℝ))=Fintype.card A ∧
    (querySends (r:=F.run) ω).ncard ≤ Fintype.card A ∧
    (Finset.univ:Finset A).card=Fintype.card A ∧
    (copiedWords (r:=F.run) ω).card ≤ Fintype.card A ∧
    (deadline:ℝ)=1000225/1000000 ∧
    (∀ a b,primaryCharge F ω a b=
      ∫ t in (0:ℝ)..(deadline:ℝ),(if a=source then epsilon else epsilon/2)*
        Saturation.ratio (F.run.rawInput t.toNNReal ω a (if b=0 then 0 else 1))) ∧
    (∀ a,focusExposure F ω a=∫ t in (0:ℝ)..(deadline:ℝ),∑ i:Fin 3,F.run.rawMode t.toNNReal ω a i) ∧
    (∀ a,writeWork F ω a=∫ t in (0:ℝ)..(deadline:ℝ),∑ i:Fin 3,∑ j:Fin 3,
      |writer (complete F.regulator) a ω t.toNNReal (.inl (i,j))|):=by
  refine ⟨by simp,query_sends_bound ω,Finset.card_univ,copied_words_bound ω,?_,?_,
    fun _ ↦ rfl,fun _ ↦ rfl⟩
  · change A640SharedReports.Fanout.readTime=1000225/1000000
    norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry]
  · intro a b
    unfold primaryCharge
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [group,mind,withFunctions]
    by_cases hb:b=0 <;> simp only [hb,ite_true,ite_false]

omit [ℱ.IsRightContinuous] in
/-- Exact same cut at the completed physical slot 1.000203, on EVERY
history, is distinguished from finite reliable native use at 1.000225.
The source retains its actual send, recipients their actual input labels;
wrong and absent source words are not removed or corrected. -/
theorem family_cut (F:Family source designated D he hn hB allowance):
    (delivery:ℝ)=1000203/1000000 ∧
    (∀ ω a,retainedBit (r:=F.run) ω a=sentQ (r:=F.run) ω) ∧
    (∀ a ω ω',retainedBit (r:=F.run) ω a=retainedBit (r:=F.run) ω' a →
      sentQ (r:=F.run) ω=sentQ (r:=F.run) ω') ∧
    (∀ ω,sentQ (r:=F.run) ω=true ↔
      Buffer.marked A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.sendEnd 1
        (F.run.records delivery ω source false).val) ∧
    1-allowance ≤ μ.real F.good ∧
    (∀ ω∈F.good,∀ a,useBit (r:=F.run) ω a=D ∧ retainedBit (r:=F.run) ω a=D):=by
  refine ⟨?_,retainedBit_all,retained_cut,sentQ_actual,F.probability,?_⟩
  · change A640SharedReports.Fanout.deliveryTime=1000203/1000000
    norm_num [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry]
  · intro ω hw a
    exact ⟨(F.reads ω hw a).2.2,F.retained ω hw a⟩

/-- P: any finite population with distinct source and return roles, either
class and original stochastic ground. H: only the positive allowance and
printed perturbation interval. Steps: none. C: the constructed family has
the complete physical accounting and an unconditional exact actual-send
cut, together with its separate finite-probability learned native use.
Neither an acquired bank nor a successful family is supplied as a premise.
The primary, focus and full-writer integrals remain actual path charges. -/
@[clause "19.28" 69]
theorem result_fanout_account_cut_L642 (source designated:A) (D:Bool)
    (hd:designated≠source) (he:0<epsilon) (hemax:epsilon ≤ perturbation)
    (ha:0<allowance) (ha1:allowance<1) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0<amplitude (Fintype.card A) allowance,
      ∃ F:Family source designated D he hn hB allowance,
      (∑ _ : A,(1:ℝ))=Fintype.card A ∧
      (Finset.univ:Finset A).card=Fintype.card A ∧
      (∀ ω,(querySends (r:=F.run) ω).ncard ≤ Fintype.card A ∧
        (copiedWords (r:=F.run) ω).card ≤ Fintype.card A) ∧
      (deadline:ℝ)=1000225/1000000 ∧ (delivery:ℝ)=1000203/1000000 ∧
      (∀ ω a b,primaryCharge F ω a b=
        ∫ t in (0:ℝ)..(deadline:ℝ),(if a=source then epsilon else epsilon/2)*
          Saturation.ratio (F.run.rawInput t.toNNReal ω a (if b=0 then 0 else 1))) ∧
      (∀ ω a,focusExposure F ω a=∫ t in (0:ℝ)..(deadline:ℝ),∑ i:Fin 3,F.run.rawMode t.toNNReal ω a i) ∧
      (∀ ω a,writeWork F ω a=∫ t in (0:ℝ)..(deadline:ℝ),∑ i:Fin 3,∑ j:Fin 3,
        |writer (complete F.regulator) a ω t.toNNReal (.inl (i,j))|) ∧
      (∀ ω a,retainedBit (r:=F.run) ω a=sentQ (r:=F.run) ω) ∧
      (∀ a ω ω',retainedBit (r:=F.run) ω a=retainedBit (r:=F.run) ω' a →
        sentQ (r:=F.run) ω=sentQ (r:=F.run) ω') ∧
      (∀ ω,sentQ (r:=F.run) ω=true ↔
        Buffer.marked A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.sendEnd 1
          (F.run.records delivery ω source false).val) ∧
      1-allowance ≤ μ.real F.good ∧
      (∀ ω∈F.good,∀ a,useBit (r:=F.run) ω a=D ∧ retainedBit (r:=F.run) ω a=D):=by
  obtain ⟨hn,⟨F⟩⟩:=family (D:=D) source designated hd he hemax ha ha1 hB hnull
  have hc:=family_cut F
  refine ⟨hn,F,by simp,Finset.card_univ,?_,?_,hc.1,?_,
    fun _ _ ↦ rfl,fun _ _ ↦ rfl,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2⟩
  · intro ω
    exact ⟨query_sends_bound ω,copied_words_bound ω⟩
  · change A640SharedReports.Fanout.readTime=1000225/1000000
    norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry]
  · intro ω a b
    exact (family_accounting F ω).2.2.2.2.2.1 a b

/-- P: any finite population with distinct source and return roles, either
class and original stochastic ground. H: only the positive allowance and
printed perturbation interval. Steps: none. C: the constructed family has
the complete physical accounting and an unconditional exact actual-send
cut, together with its separate finite-probability learned native use.
Neither an acquired bank nor a successful family is supplied as a premise.
The primary, focus and full-writer integrals remain actual path charges. -/
@[clause "19.28" 68]
theorem result_fanout_account_cut_L642_clause_68 (source designated:A) (D:Bool)
    (hd:designated≠source) (he:0<epsilon) (hemax:epsilon ≤ perturbation)
    (ha:0<allowance) (ha1:allowance<1) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0<amplitude (Fintype.card A) allowance,
      ∃ F:Family source designated D he hn hB allowance,
      (∑ _ : A,(1:ℝ))=Fintype.card A ∧
      (Finset.univ:Finset A).card=Fintype.card A ∧
      (∀ ω,(querySends (r:=F.run) ω).ncard ≤ Fintype.card A ∧
        (copiedWords (r:=F.run) ω).card ≤ Fintype.card A) ∧
      (deadline:ℝ)=1000225/1000000 ∧ (delivery:ℝ)=1000203/1000000 ∧
      (∀ ω a b,primaryCharge F ω a b=
        ∫ t in (0:ℝ)..(deadline:ℝ),(if a=source then epsilon else epsilon/2)*
          Saturation.ratio (F.run.rawInput t.toNNReal ω a (if b=0 then 0 else 1))) ∧
      (∀ ω a,focusExposure F ω a=∫ t in (0:ℝ)..(deadline:ℝ),∑ i:Fin 3,F.run.rawMode t.toNNReal ω a i) ∧
      (∀ ω a,writeWork F ω a=∫ t in (0:ℝ)..(deadline:ℝ),∑ i:Fin 3,∑ j:Fin 3,
        |writer (complete F.regulator) a ω t.toNNReal (.inl (i,j))|) ∧
      (∀ ω a,retainedBit (r:=F.run) ω a=sentQ (r:=F.run) ω) ∧
      (∀ a ω ω',retainedBit (r:=F.run) ω a=retainedBit (r:=F.run) ω' a →
        sentQ (r:=F.run) ω=sentQ (r:=F.run) ω') ∧
      (∀ ω,sentQ (r:=F.run) ω=true ↔
        Buffer.marked A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.sendEnd 1
          (F.run.records delivery ω source false).val) ∧
      1-allowance ≤ μ.real F.good ∧
      (∀ ω∈F.good,∀ a,useBit (r:=F.run) ω a=D ∧ retainedBit (r:=F.run) ω a=D):=by
  obtain ⟨hn,⟨F⟩⟩:=family (D:=D) source designated hd he hemax ha ha1 hB hnull
  have hc:=family_cut F
  refine ⟨hn,F,by simp,Finset.card_univ,?_,?_,hc.1,?_,
    fun _ _ ↦ rfl,fun _ _ ↦ rfl,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2⟩
  · intro ω
    exact ⟨query_sends_bound ω,copied_words_bound ω⟩
  · change A640SharedReports.Fanout.readTime=1000225/1000000
    norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry]
  · intro ω a b
    exact (family_accounting F ω).2.2.2.2.2.1 a b

end
end MindFormal.A640SharedReports.Source.Fanout
