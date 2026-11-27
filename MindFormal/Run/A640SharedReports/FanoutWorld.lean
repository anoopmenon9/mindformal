import MindFormal.Run.A640SharedReports.Buffer
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Tools.A640SharedReports.AcquisitionConstants

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Fanout
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def queryEntry:ℝ:=1+1/5000
def sendEnd:ℝ:=queryEntry+1/500000
def deliveryTime:ℝ:=queryEntry+3/1000000
def readTime:ℝ:=queryEntry+1/40000

variable {A:Type*}

/-- Every recipient has one incoming actual label. The source receives the
word of one designated recipient. No hidden native state is an argument. -/
def incoming (source designated:A) (a:A):A:=if a=source then designated else source

def cue (source:A) (D:Bool) (a:A) (i:Fin 3):ℝ:=
  if a=source then (if D ∧ i=1 then 1/10 else 0) else (if i=0 then 1/10 else 0)
def wordInput (label:Fin 3⊕Unit) (i:Fin 3):ℝ:=
  if label=Sum.inl i ∧ i≠2 then 1/10 else 0

def stream (source designated:A) (D:Bool) (t:ℝ)
    (h:A→FiniteActionHistory (Fin 3)) (a:A) (i:Fin 3):ℝ:=
  if t<1 then teachingInput else if t<queryEntry then 0 else
    cue source D a i + if deliveryTime ≤ t then
      wordInput (Buffer.copied queryEntry sendEnd (h (incoming source designated a))) i else 0

theorem cue_bounds (source:A) (D:Bool) (a:A) (i:Fin 3):
    cue source D a i∈Icc (0:ℝ) (1/10):=by
  unfold cue
  split_ifs <;> norm_num

theorem word_bounds (label:Fin 3⊕Unit) (i:Fin 3):
    wordInput label i∈Icc (0:ℝ) (1/10):=by
  unfold wordInput
  split_ifs <;> norm_num

theorem stream_bounds (source designated:A) (D:Bool) (t:ℝ)
    (h:A→FiniteActionHistory (Fin 3)) (a:A) (i:Fin 3):
    stream source designated D t h a i∈Icc (0:ℝ) (1/5):=by
  have hc:=cue_bounds source D a i
  have hw:=word_bounds (Buffer.copied queryEntry sendEnd (h (incoming source designated a))) i
  have hu:=teachingInput_bounds
  simp only [mem_Icc] at hc hw
  unfold stream
  split_ifs <;> constructor <;> linarith

theorem stream_measurable (source designated:A) (D:Bool):
    Measurable (fun p:ℝ×(A→FiniteActionHistory (Fin 3)) ↦
      stream source designated D p.1 p.2):=by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  have hl:Measurable (fun p:ℝ×(A→FiniteActionHistory (Fin 3)) ↦
      Buffer.copied queryEntry sendEnd (p.2 (incoming source designated a))):=
    (Buffer.measurable_copied queryEntry sendEnd).comp
      ((measurable_pi_apply (incoming source designated a)).comp measurable_snd)
  have hw:Measurable (fun p:ℝ×(A→FiniteActionHistory (Fin 3)) ↦
      wordInput (Buffer.copied queryEntry sendEnd (p.2 (incoming source designated a))) i):=by
    exact measurable_const.ite ((measurableSet_eq_fun hl measurable_const).inter
      (MeasurableSet.const (i≠2))) measurable_const
  unfold stream
  exact measurable_const.ite (measurableSet_lt measurable_fst measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_fst measurable_const)
      (measurable_const.add (hw.ite (measurableSet_le measurable_const measurable_fst)
        measurable_const)))

variable {Ω:Type*} [mΩ:MeasurableSpace Ω]

def world [Fintype A] (μ:Measure Ω) (ℱ:Filtration ℝ≥0 mΩ) (source designated:A) (D:Bool):
    PrimitiveWorld (A:=A) (N:=fun _ ↦ 3) μ ℱ (fun _ ↦ (Finset.univ:Finset (Fin 3))) where
  emit t h _:=stream source designated D t h
  joint:=by
    have ht:Measurable (fun p:ℝ≥0×(ActionHistories A (fun _ ↦ 3)×Ω) ↦ (p.1:ℝ)):=
      measurable_coe_nnreal_real.comp measurable_fst
    have hh:Measurable (fun p:ℝ≥0×(ActionHistories A (fun _ ↦ 3)×Ω) ↦
        fun a ↦ actionPast p.1 (p.2.1 a).val):=by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp (ht.prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact (stream_measurable source designated D).comp (ht.prodMk hh)
  progressive:=by
    intro H
    let :MeasurableSpace Ω:=ℱ H
    have ht:Measurable (fun p:Iic H×(ActionHistories A (fun _ ↦ 3)×Ω) ↦ ((p.1:ℝ≥0):ℝ)):=
      measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have hh:Measurable (fun p:Iic H×(ActionHistories A (fun _ ↦ 3)×Ω) ↦
        fun a ↦ actionPast p.1 (p.2.1 a).val):=by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp (ht.prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact (stream_measurable source designated D).comp (ht.prodMk hh)
  common_bound:=.of_forall fun _ h _ ↦ ⟨1/5,by norm_num,fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have hb:=stream_bounds source designated D t (fun a ↦ actionPast t (h a).val) a i
    simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2⟩
  nonnegative:=fun t h _ a i ↦ (stream_bounds source designated D t _ a i).1
  off_sensed:=by intros;simp_all

/-- The fixed slot has no supplied answer content, including wrong-message
histories. Its q coordinate literally records whether q was copied. -/
theorem delivered_q_iff (source designated:A) (D:Bool) (a:A) (ha:a≠source)
    (h:A→FiniteActionHistory (Fin 3)):
    stream source designated D deliveryTime h a 1=1/10 ↔
      Buffer.copied queryEntry sendEnd (h source)=Sum.inl 1:=by
  have ht:¬deliveryTime<1:=by norm_num [deliveryTime,queryEntry]
  have hq:¬deliveryTime<queryEntry:=by norm_num [deliveryTime,queryEntry]
  simp only [stream,ht,hq,ite_false,le_refl,ite_true,incoming,ha,cue,wordInput]
  norm_num

end
end MindFormal.A640SharedReports.Fanout
