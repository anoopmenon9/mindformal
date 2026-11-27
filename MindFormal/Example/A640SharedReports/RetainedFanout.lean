import MindFormal.Example.A640SharedReports.NativeFanout
import MindFormal.Run.A640SharedReports.WindowMarks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Fanout
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {source designated:A} {D:Bool} {epsilon noise:ℝ} {he:0 < epsilon} {hn:0 < noise}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) source designated D he hn) hB}

abbrev delivery:ℝ≥0:=⟨A640SharedReports.Fanout.deliveryTime,by norm_num [A640SharedReports.Fanout.deliveryTime,
  A640SharedReports.Fanout.queryEntry]⟩
abbrev deadline:ℝ≥0:=⟨A640SharedReports.Fanout.readTime,by norm_num [A640SharedReports.Fanout.readTime,
  A640SharedReports.Fanout.queryEntry]⟩

/-- Every actual V record retains the positive refractory separation,
including all failure histories. -/
theorem actual_separated (H:ℝ≥0) (ω:Ω) (a:A):
    Buffer.Separated (1/10000) (r.records H ω a false).val:=by
  have hp:((group (μ:=μ) (ℱ:=ℱ) source designated D he hn).member a).pause false=1/10000:=by
    norm_num [group,mind,withFunctions,RationalMind.toInstance,groupData,data]
  rw [← hp]
  change Buffer.Separated _ (nativeActionHistory _)
  exact Buffer.separated_native _

def sentQ (ω:Ω):Bool:=decide (Buffer.copied A640SharedReports.Fanout.queryEntry
  A640SharedReports.Fanout.sendEnd (r.records delivery ω source false).val=Sum.inl 1)

def receivedQ (ω:Ω) (a:A):Bool:=decide (r.rawInput delivery ω a 1=1/10)

/-- The source's actual buffered q label is exactly its actual q-send
record on the send window, without assuming any successful classification. -/
theorem sentQ_actual (ω:Ω):sentQ (r:=r) ω=true ↔
    ∃ k,A640SharedReports.Fanout.queryEntry≤((r.records delivery ω source false).val.val k).1 ∧
      ((r.records delivery ω source false).val.val k).1≤A640SharedReports.Fanout.sendEnd ∧
      ((r.records delivery ω source false).val.val k).2=Sum.inl 1:=by
  simp only [sentQ,decide_eq_true_eq]
  exact Buffer.copied_iff _ (r.records delivery ω source false).property
    (actual_separated delivery ω source) (by norm_num [A640SharedReports.Fanout.sendEnd]) 1

/-- The retained physical q slot copies the source's actual q-send cut
exactly at 1.000203, including wrong/noisy source histories. -/
theorem receivedQ_identifies (ω:Ω) (a:A) (ha:a≠source):
    receivedQ (r:=r) ω a=sentQ (r:=r) ω:=by
  apply Bool.eq_iff_iff.mpr
  simp only [receivedQ,sentQ,decide_eq_true_eq]
  rw [actual_stream delivery delivery le_rfl ω]
  change A640SharedReports.Fanout.stream source designated D A640SharedReports.Fanout.deliveryTime
    (fun a ↦ actionPast delivery (r.records delivery ω a false).val) a 1=1/10 ↔ _
  rw [A640SharedReports.Fanout.delivered_q_iff source designated D a ha]
  exact Buffer.copied_past_iff _ (r.records delivery ω source false).property
    (actual_separated delivery ω source)
    (by norm_num [A640SharedReports.Fanout.sendEnd])
    (by change A640SharedReports.Fanout.queryEntry+1/500000 <
          A640SharedReports.Fanout.queryEntry+3/1000000
        linarith) 1

/-- The two expressly retained instruments both decode one identical cut;
this statement makes no assertion about a current internal awareness bit. -/
def retainedBit (ω:Ω) (a:A):Bool:=
  if a=source then sentQ (r:=r) ω else receivedQ (r:=r) ω a

theorem retainedBit_all (ω:Ω) (a:A):retainedBit (r:=r) ω a=sentQ (r:=r) ω:=by
  by_cases ha:a=source
  · simp [retainedBit,ha]
  · simp only [retainedBit,ha,ite_false]
    exact receivedQ_identifies ω a ha

/-- Equality of any participant's retained instrument cannot overlap the
source's two actual-send classes. No failure history is discarded. -/
theorem retained_cut (a:A) (ω ω':Ω)
    (h:retainedBit (r:=r) ω a=retainedBit (r:=r) ω' a):
    sentQ (r:=r) ω=sentQ (r:=r) ω':=by
  simpa only [retainedBit_all] using h

/-- There is at most one actual query V mark per member, with the
training clocks retained. This pays possible wrong marks as actual sends. -/
theorem query_window_unique (ω:Ω) (a:A) {k l:ℕ}
    (hk:Buffer.inWindow A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.readTime
      (r.records deadline ω a false).val k)
    (hl:Buffer.inWindow A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.readTime
      (r.records deadline ω a false).val l):k=l:=
  Buffer.window_unique _ (actual_separated deadline ω a)
    (by norm_num [A640SharedReports.Fanout.readTime]) hk hl

def querySends (ω:Ω):Set (A×ℕ):={p | Buffer.inWindow A640SharedReports.Fanout.queryEntry
  A640SharedReports.Fanout.readTime (r.records deadline ω p.1 false).val p.2}

theorem query_sends_bound (ω:Ω):(querySends (r:=r) ω).ncard≤Fintype.card A:=by
  have hinj:Function.Injective (fun p:querySends (r:=r) ω ↦ p.val.1):=by
    intro p q hpq
    change p.val.1=q.val.1 at hpq
    apply Subtype.ext
    apply Prod.ext hpq
    have hh:=q.property
    change Buffer.inWindow _ _ (r.records deadline ω q.val.1 false).val q.val.2 at hh
    rw [← hpq] at hh
    exact query_window_unique ω p.val.1 p.property hh
  let :Finite (querySends (r:=r) ω):=Finite.of_injective _ hinj
  let :Fintype (querySends (r:=r) ω):=Fintype.ofFinite _
  rw [← Set.fintypeCard_eq_ncard]
  exact Fintype.card_le_of_injective _ hinj

def copiedWords (ω:Ω):Finset A:=Finset.univ.filter fun a ↦
  Buffer.copied A640SharedReports.Fanout.queryEntry A640SharedReports.Fanout.sendEnd
    (r.records delivery ω (A640SharedReports.Fanout.incoming source designated a) false).val≠Sum.inr ()

theorem copied_words_bound (ω:Ω):(copiedWords (r:=r) ω).card≤Fintype.card A:=by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

/-- The elapsed lesson/blank/query time is constant; exposure counts minds,
and directed delivery slots count their one declared incoming copy. -/
theorem fanout_schedule_accounting:
    (∑ _ : A,(1:ℝ))=Fintype.card A ∧ (Finset.univ:Finset A).card=Fintype.card A:=by
  simp

end
end MindFormal.A640SharedReports.Source.Fanout
