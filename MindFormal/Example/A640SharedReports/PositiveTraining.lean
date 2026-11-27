import MindFormal.Example.A640SharedReports.BTraining
import MindFormal.Example.A640SharedReports.Blank
import MindFormal.Tools.A595Carried.IntegralBarrier

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {H:ℝ≥0} (R:LearningReference (comparisonData true) H)
  (hstart:R.start.val=0) (hH:1≤(H:ℝ))
  (hu:∀ s∈Ioo (0:ℝ) 1,R.input s=fun _ ↦ teachingInput)
include hstart hH hu

theorem b_training_nonnegative {t:ℝ} (ht:t∈Icc 0 1) (i j:Fin 3):
    0≤refW R t i j:=by
  have bank:=b_training_bank R hstart hH hu
  have bounds:=stopped_b_training R hstart hH hu ht
    (fun s hs k l ↦ (bank.1 s ⟨hs.1,hs.2.trans ht.2⟩ k l).le)
  let F:ℝ→ℝ:=fun s ↦ teachingGain*trainingBracket (refX R s) (refR R s) (refW R s) i j
  have hx:=refX_continuous R
  have hr:=refR_continuous R
  have hw:=refW_continuous R
  have hFc:Continuous F:=by dsimp [F,trainingBracket];fun_prop
  have he:∀ s∈Icc 0 t,refW R s i j=∫ u in 0..s,F u:=by
    intro s hs
    rw [ref_training_relation R hstart hH hu i j ⟨hs.1,hs.2.trans ht.2⟩,
      intervalIntegral.integral_const_mul]
  apply integral_lower ht.1 (fun s ↦ refW R s i j) F
    (((continuous_apply j).comp ((continuous_apply i).comp hw))) (hFc.intervalIntegrable 0 t)
    (fun a ha ↦ by
      rw [he t ⟨ht.1,le_rfl⟩,he a ha]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hFc.intervalIntegrable (μ:=volume) 0 a) (hFc.intervalIntegrable (μ:=volume) a t)])
    (by change 0≤refState R 0 (.inl (i,j));rw [ref_zero R hstart];rfl)
  intro s hs hneg
  have hp:|∑ k,refW R s i k*refX R s k|≤3*(8/10000000)*(3/250):=by
    calc
      _ ≤ ∑ k,|refW R s i k| * |refX R s k|:=by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun k:Fin 3 ↦ refW R s i k*refX R s k) Finset.univ
      _ ≤ ∑ _k:Fin 3,(8/10000000)*(3/250):=Finset.sum_le_sum fun k _ ↦
        mul_le_mul (bank.2 s ⟨hs.1,hs.2.trans ht.2⟩ i k) (bounds s hs k).1
          (abs_nonneg _) (by norm_num)
      _ = _:=by simp;ring
  have hU:(1/10:ℝ)<teachingInput:=by norm_num [teachingInput]
  have hu0:0≤teachingInput-∑ k,refW R s i k*refX R s k:=by
    linarith [(abs_le.mp hp).2]
  have hr0:=ref_trace_nonnegative R s j
  have hx0:=ref_activity_nonnegative R s i
  have hv:0≤refR R s j-refW R s i j:=by linarith
  dsimp [F,trainingBracket]
  exact mul_nonneg teachingGain_positive.le
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) hu0)
      (mul_nonneg (mul_nonneg (by norm_num) hx0) hv))

end
end MindFormal.A640SharedReports.Source
