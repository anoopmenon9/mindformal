import MindFormal.Run.A640SharedReports.LabelBuffer
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Tools.A640SharedReports.AcquisitionConstants

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Pair
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def entry:ℝ:=1+1/5000
def qEnd:ℝ:=entry+1/250000
def quench:ℝ:=entry+1/200000
def exportEnd:ℝ:=entry+3/200000
def queryEntry:ℝ:=exportEnd+1/25000
def readTime:ℝ:=queryEntry+1/40000

def qSent (h:FiniteActionHistory (Fin 3)):Prop:=Buffer.marked entry qEnd 1 h
def pSent (h:FiniteActionHistory (Fin 3)):Prop:=Buffer.marked entry exportEnd 0 h

def exportWord (P Q:Bool) (quenched:Bool) (i:Fin 3):ℝ:=
  if i=0 then (if P then 1 else 0) else if i=1 then
    (if quenched then 0 else 2+(if Q then 1 else 0)) else 0

def stream (P Q:Bool) (t:ℝ) (h:Fin 2→FiniteActionHistory (Fin 3)) (a:Fin 2) (i:Fin 3):ℝ:=
  if t<1 then teachingInput else if t<entry then 0 else
  if t<exportEnd then exportWord P Q (decide (quench ≤ t ∧ qSent (h a))) i else
  if t<queryEntry then 0 else
    if i=0 ∧ pSent (h 0) then 1/10 else if i=1 ∧ qSent (h 1) then 1/10 else 0

theorem export_bounds (P Q q:Bool) (i:Fin 3):exportWord P Q q i∈Icc (0:ℝ) 3:=by
  cases P <;> cases Q <;> cases q <;> fin_cases i <;> norm_num [exportWord]

theorem stream_bounds (P Q:Bool) (t:ℝ) (h:Fin 2→FiniteActionHistory (Fin 3)) (a:Fin 2) (i:Fin 3):
    stream P Q t h a i∈Icc (0:ℝ) 3:=by
  have he:=export_bounds P Q (decide (quench ≤ t ∧ qSent (h a))) i
  have ht:=teachingInput_bounds
  unfold stream
  split_ifs <;> try norm_num
  · exact ⟨ht.1.le,ht.2.le.trans (by norm_num)⟩
  · exact he

theorem stream_measurable (P Q:Bool):
    Measurable (fun p:ℝ×(Fin 2→FiniteActionHistory (Fin 3)) ↦ stream P Q p.1 p.2):=by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  have hq (b:Fin 2):MeasurableSet {p:ℝ×(Fin 2→FiniteActionHistory (Fin 3)) | qSent (p.2 b)}:=
    (Buffer.measurable_marked entry qEnd 1).preimage
      ((measurable_pi_apply b).comp measurable_snd)
  have hp:MeasurableSet {p:ℝ×(Fin 2→FiniteActionHistory (Fin 3)) | pSent (p.2 0)}:=
    (Buffer.measurable_marked entry exportEnd 0).preimage
      ((measurable_pi_apply 0).comp measurable_snd)
  have hqu:MeasurableSet {p:ℝ×(Fin 2→FiniteActionHistory (Fin 3)) |
      quench ≤ p.1 ∧ qSent (p.2 a)}:=
    (measurableSet_le measurable_const measurable_fst).inter (hq a)
  have he:Measurable (fun p:ℝ×(Fin 2→FiniteActionHistory (Fin 3)) ↦
      exportWord P Q (decide (quench ≤ p.1 ∧ qSent (p.2 a))) i):=by
    by_cases hi:i=0
    · simp only [exportWord,hi,ite_true];exact measurable_const
    · by_cases hj:i=1
      · simp only [exportWord,hj,Fin.reduceEq,ite_false,ite_true,decide_eq_true_eq]
        exact measurable_const.ite hqu measurable_const
      · simp only [exportWord,hi,hj,ite_false];exact measurable_const
  have hr:Measurable (fun p:ℝ×(Fin 2→FiniteActionHistory (Fin 3)) ↦
      if i=0 ∧ pSent (p.2 0) then (1/10:ℝ) else if i=1 ∧ qSent (p.2 1) then 1/10 else 0):=
    measurable_const.ite ((MeasurableSet.const (i=0)).inter hp)
      (measurable_const.ite ((MeasurableSet.const (i=1)).inter (hq 1)) measurable_const)
  exact measurable_const.ite (measurableSet_lt measurable_fst measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_fst measurable_const)
      (he.ite (measurableSet_lt measurable_fst measurable_const)
        (measurable_const.ite (measurableSet_lt measurable_fst measurable_const) hr)))

variable {Ω:Type*} [mΩ:MeasurableSpace Ω]

/-- One common fresh word, quenching only an actual q send, and a fixed
selected-label return. No state or desired class is read by the interface. -/
def world (μ:Measure Ω) (ℱ:Filtration ℝ≥0 mΩ) (P Q:Bool):
    PrimitiveWorld (A:=Fin 2) (N:=fun _ ↦ 3) μ ℱ (fun _ ↦ (Finset.univ:Finset (Fin 3))) where
  emit t h _:=stream P Q t h
  joint:=by
    have ht:Measurable (fun p:ℝ≥0×(ActionHistories (Fin 2) (fun _ ↦ 3)×Ω) ↦ (p.1:ℝ)):=
      measurable_coe_nnreal_real.comp measurable_fst
    have hh:Measurable (fun p:ℝ≥0×(ActionHistories (Fin 2) (fun _ ↦ 3)×Ω) ↦
        fun a ↦ actionPast p.1 (p.2.1 a).val):=by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp (ht.prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact (stream_measurable P Q).comp (ht.prodMk hh)
  progressive:=by
    intro H
    let :MeasurableSpace Ω:=ℱ H
    have ht:Measurable (fun p:Iic H×(ActionHistories (Fin 2) (fun _ ↦ 3)×Ω) ↦ ((p.1:ℝ≥0):ℝ)):=
      measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have hh:Measurable (fun p:Iic H×(ActionHistories (Fin 2) (fun _ ↦ 3)×Ω) ↦
        fun a ↦ actionPast p.1 (p.2.1 a).val):=by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp (ht.prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact (stream_measurable P Q).comp (ht.prodMk hh)
  common_bound:=.of_forall fun _ h _ ↦ ⟨3,by norm_num,fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have hb:=stream_bounds P Q t (fun a ↦ actionPast t (h a).val) a i
    simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2⟩
  nonnegative:=fun t h _ a i ↦ (stream_bounds P Q t _ a i).1
  off_sensed:=by intros;simp_all

end
end MindFormal.A640SharedReports.Pair
