import MindFormal.Example.A640SharedReports.TrainingSystem
import MindFormal.Tools.A617Judgment.SupportCapClosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem ref_zero (hstart:R.start.val=0):refState R 0=0:=by
  rw [refState_at R ⟨le_rfl,H.coe_nonneg⟩,learningReference_initial,hstart]

theorem ref_activity_nonnegative (t:ℝ) (i:Fin 3):0≤refX R t i:=
  (R.realPath t).property.1 i

theorem ref_activity_unit (hstart:R.start.val=0) {t:ℝ} (ht:t∈Icc (0:ℝ) H) (i:Fin 3):
    |refX R t i|≤1:=by
  rw [abs_of_nonneg (ref_activity_nonnegative R t i)]
  have hb:∀ s∈Ioc 0 t,R.target i s≤1:=by
    intro s _
    have hh:=(assembledTarget_bounds (comparisonData floor) (R.input s) (R.mode s)
      (refState R s) i).2
    change R.target i s<1-(comparisonData floor).activity.g at hh
    have hg:0<(comparisonData floor).activity.g:=(comparisonData floor).activity.g_pos
    exact le_of_lt (by linarith)
  have hh:refX R t i≤referenceActivity (comparisonData floor).activity.ν 1 (refX R 0 i) t:=by
    simpa only [refX,refState,mindActivity,sub_zero] using
      (learningReference_activity_bounds R i le_rfl ht.1 ht.2).2 hb
  have hz:refX R 0 i=0:=by change refState R 0 _=0;rw [ref_zero R hstart];rfl
  rw [hz] at hh
  unfold referenceActivity at hh
  linarith [Real.exp_pos (-(comparisonData floor).activity.ν*t)]

variable {H:ℝ≥0} (R:LearningReference (comparisonData false) H)
  (hstart:R.start.val=0) (hH:1≤(H:ℝ))
  (hu:∀ s∈Ioo (0:ℝ) 1,R.input s=fun _ ↦ teachingInput)

include hstart hH hu

/-- Stopping only the nine signed links suffices. The full pool gives a
first activity cap; that cap then sharpens the activity and D4 ramp errors. -/
theorem stopped_training_bounds {t:ℝ} (ht:t∈Icc 0 1)
    (hstop:∀ s∈Icc 0 t,∀ i j,|refW R s i j|≤1/50000):
    (∀ s∈Icc 0 t,∀ i,|refX R s i|≤3/25 ∧ |refR R s i|≤3/25) ∧
    (∀ s∈Icc 0 t,∀ i,|refX R s i-1/10|≤
      (1/10)*Real.exp (-1000000*s)+288/10000000) ∧
    (∀ s∈Icc 0 t,∀ i,|refR R s i-1/10|≤
      (1/10)*(1+1000000*s)*Real.exp (-1000000*s)+288/10000000):=by
  have hsub {s:ℝ} (hs:s∈Icc 0 t):s∈Icc 0 1:=⟨hs.1,hs.2.trans ht.2⟩
  have htc (i:Fin 3):Continuous (fun s ↦ trainingTarget 1 (refX R s) (refW R s) i):=
    training_target_continuous (by norm_num) _ _ (refX_continuous R) (refW_continuous R) i
  have hxcap:∀ s∈Icc 0 t,∀ i,|refX R s i|≤3/25:=by
    intro s hs i
    rw [ref_training_activity R hstart hH hu i (hsub hs)]
    simp only [Bool.false_eq_true,ite_false]
    have hb:=expConv_bounds (by norm_num : (0:ℝ)<1000000) hs.1 (le_rfl : (0:ℝ)≤0)
      ((htc i).intervalIntegrable 0 s) (fun u _ ↦ le_max_right _ _)
      (M:=10024/100000) (fun u hu' ↦ by
        have hu0:u∈Icc 0 t:=⟨hu'.1,hu'.2.trans hs.2⟩
        have hd:=training_target_distance (by norm_num : (1:ℝ)≤1) (by norm_num : (0:ℝ)≤1/50000)
          (refX R u) (refW R u)
          (fun k ↦ ref_activity_unit R hstart ⟨hu'.1,(hsub hu0).2.trans hH⟩ k)
          (hstop u hu0) i
        rw [training_target_held] at hd
        linarith [(abs_le.mp hd).2])
    rw [abs_of_nonneg hb.1]
    norm_num at hb
    exact hb.2.trans (by norm_num)
  have hrcap:∀ s∈Icc 0 t,∀ i,|refR R s i|≤3/25:=by
    intro s hs i
    rw [ref_trace R hstart i ⟨hs.1,(hsub hs).2.trans hH⟩]
    have hh:=expConv_bounds (by norm_num : (0:ℝ)<1000000) hs.1 (le_rfl : (0:ℝ)≤0)
      (((continuous_apply i).comp (refX_continuous R)).intervalIntegrable 0 s)
      (fun u _ ↦ ref_activity_nonnegative R u i)
      (fun u hu' ↦ (le_abs_self _).trans (hxcap u ⟨hu'.1,hu'.2.trans hs.2⟩ i))
    simp only [Function.comp_def] at hh
    rw [abs_of_nonneg hh.1]
    simpa only [max_eq_right (by norm_num : (0:ℝ)≤3/25)] using hh.2
  have hxerr:∀ s∈Icc 0 t,∀ i,|refX R s i-1/10|≤
      (1/10)*Real.exp (-1000000*s)+288/10000000:=by
    intro s hs i
    rw [ref_training_activity R hstart hH hu i (hsub hs)]
    simp only [Bool.false_eq_true,ite_false]
    apply filter_held_error (by norm_num) (by norm_num) (by norm_num) hs.1
      _ ((htc i).intervalIntegrable 0 s)
    intro u hu'
    have hd:=training_target_distance (by norm_num : (1:ℝ)≤1) (by norm_num : (0:ℝ)≤1/50000)
      (refX R u) (refW R u) (hxcap u ⟨hu'.1,hu'.2.trans hs.2⟩)
      (hstop u ⟨hu'.1,hu'.2.trans hs.2⟩) i
    rw [training_target_held] at hd
    convert hd using 1
    norm_num
  refine ⟨fun s hs i ↦ ⟨hxcap s hs i,hrcap s hs i⟩,hxerr,?_⟩
  intro s hs i
  rw [ref_trace R hstart i ⟨hs.1,(hsub hs).2.trans hH⟩]
  exact two_filter_errors (by norm_num) (by norm_num) (by norm_num) hs.1
    _ ((continuous_apply i).comp (refX_continuous R))
    (fun u hu' ↦ hxerr u ⟨hu'.1,hu'.2.trans hs.2⟩ i)

end
end MindFormal.A640SharedReports.Source
