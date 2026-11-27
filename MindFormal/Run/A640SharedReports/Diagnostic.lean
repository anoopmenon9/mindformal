import MindFormal.Run.GroupsWorld.PrimitiveWorld
import MindFormal.Tools.A640SharedReports.AcquisitionConstants

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.Diagnostic
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def word (t:ℝ) (i:Fin 3):ℝ:=
  if t<1 then teachingInput else if t<1+1/5000 then 0 else if i=2 then 0 else 1/10

theorem word_bounds (t:ℝ) (i:Fin 3):word t i∈Icc (0:ℝ) 1:=by
  have hu:=teachingInput_bounds
  unfold word
  split_ifs <;> try norm_num
  exact ⟨hu.1.le,hu.2.le.trans (by norm_num)⟩

theorem word_measurable:Measurable word:=by
  apply Measurable.of_eval
  intro i
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)

variable {Ω:Type*} [mΩ:MeasurableSpace Ω]
/-- A common acquired diagnostic, separate from the scored label protocol.
The external word presents two cues after the same preparation to both
settings; neither member receives a partner's state or a supplied answer. -/
def world (μ:Measure Ω) (ℱ:Filtration ℝ≥0 mΩ):
    PrimitiveWorld (A:=Fin 2) (N:=fun _ ↦ 3) μ ℱ (fun _ ↦ Finset.univ) where
  emit t _ _ _:=word t
  joint:=by
    apply Measurable.of_eval
    intro a
    exact word_measurable.comp (measurable_coe_nnreal_real.comp measurable_fst)
  progressive:=by
    intro H
    let :MeasurableSpace Ω:=ℱ H
    apply Measurable.of_eval
    intro a
    exact word_measurable.comp (measurable_coe_nnreal_real.comp
      (measurable_subtype_coe.comp measurable_fst))
  common_bound:=.of_forall fun _ _ _ ↦ ⟨1,by norm_num,fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have hb:=word_bounds t i
    simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2⟩
  nonnegative:=fun t _ _ a i ↦ (word_bounds t i).1
  off_sensed:=by intros;simp_all

end
end MindFormal.A640SharedReports.Diagnostic
