import MindFormal.Example.A695LearningValue.HelpfulPrimitives
import MindFormal.Run.A695LearningValue.ZeroReference
import MindFormal.Tools.A695LearningValue.IntegralBarrier
import MindFormal.Tools.ReflectedLinear.Trace

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem x_continuous (eps : ℝ) (i : Fin 2) : Continuous (x eps i) := by
  unfold x mindActivity
  exact (continuous_apply (.inr (.inl i))).comp (R eps).state.continuous
theorem r_continuous (eps : ℝ) (i : Fin 2) : Continuous (r eps i) := by
  unfold r mindTrace
  exact (continuous_apply (.inr (.inr (.inr (i,()))))).comp (R eps).state.continuous
theorem w_continuous (eps : ℝ) (i j : Fin 2) : Continuous (w eps i j) := by
  unfold w mindRelation
  exact (continuous_apply (.inl (i,j))).comp (R eps).state.continuous

theorem x_nonnegative (eps : ℝ) (i : Fin 2) (t : ℝ) : 0 ≤ x eps i t :=
  ((R eps).realPath t).property.1 i
theorem r_nonnegative (eps : ℝ) (i : Fin 2) (t : ℝ) : 0 ≤ r eps i t :=
  ((R eps).realPath t).property.2 i ()

theorem target_bounds (eps : ℝ) (i : Fin 2) (t : ℝ) :
    0 ≤ target eps i t ∧ target eps i t < 99/100 := by
  have hh := assembledTarget_bounds (R eps).data ((R eps).input t)
    ((R eps).pulse t) ((R eps).state t) i
  simpa only [data_sigma,data_g,target,show (1:ℝ)-1/100=99/100 by norm_num] using hh

theorem x_drift_integrable (eps : ℝ) (i : Fin 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun z ↦ target eps i z-x eps i z) volume s t := by
  have hh := physicalGlobal_drift_coordinate_integrable (R eps) (.inr (.inl i)) hs hst
  change IntervalIntegrable (fun z ↦ (R eps).data.activity.ν *
    (normalizedTarget (R eps).data.activity.σ (R eps).data.activity.g
      (assembledInputs (R eps).data ((R eps).input z) ((R eps).pulse z) ((R eps).state z)) i-
      x eps i z)) volume s t at hh
  simpa only [data_nu,data_sigma,data_g,one_mul,target] using hh

theorem x_increment (eps : ℝ) (i : Fin 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    x eps i t-x eps i s=∫ z in s..t,target eps i z-x eps i z := by
  have hh := zeroReference_increment (R eps) rfl hs hst (.inr (.inl i))
  change x eps i t-x eps i s=∫ z in s..t,(R eps).data.activity.ν *
    (normalizedTarget (R eps).data.activity.σ (R eps).data.activity.g
      (assembledInputs (R eps).data ((R eps).input z) ((R eps).pulse z) ((R eps).state z)) i-
      x eps i z) at hh
  simpa only [data_nu,data_sigma,data_g,one_mul,target] using hh

theorem target_total (eps t : ℝ) : target eps 0 t+target eps 1 t ≤ 99/100 := by
  let J := assembledInputs (R eps).data ((R eps).input t) ((R eps).pulse t) ((R eps).state t)
  have hn (i : Fin 2) : 0 ≤ J i := (R eps).data.transform.nonneg _
  have hp := pool_pos 1 J (by norm_num) hn
  have hs : J 0/pool 1 J+J 1/pool 1 J ≤ 1 := by
    rw [← add_div]
    apply (div_le_one hp).mpr
    dsimp [pool]
    rw [Fin.sum_univ_two]
    linarith
  have h0n := div_nonneg (hn 0) hp.le
  have h1n := div_nonneg (hn 1) hp.le
  change max (J 0/pool 1 J-1/100) 0+max (J 1/pool 1 J-1/100) 0 ≤ 99/100
  by_cases h0 : 0 ≤ J 0/pool 1 J-1/100
  · rw [max_eq_left h0]
    by_cases h1 : 0 ≤ J 1/pool 1 J-1/100
    · rw [max_eq_left h1]
      linarith
    · rw [max_eq_right (le_of_not_ge h1)]
      linarith
  · rw [max_eq_right (le_of_not_ge h0)]
    by_cases h1 : 0 ≤ J 1/pool 1 J-1/100
    · rw [max_eq_left h1]
      linarith
    · rw [max_eq_right (le_of_not_ge h1)]
      norm_num

/-- The total activity cap is derived from the complete clipped pool,
including both self relations and both receiver rows. -/
theorem x_total (eps : ℝ) {t : ℝ} (ht : 0 ≤ t) : x eps 0 t+x eps 1 t ≤ 1 := by
  have hh := integral_upper_from (K := 1) ht (fun s ↦ x eps 0 s+x eps 1 s)
    (fun s ↦ (target eps 0 s-x eps 0 s)+(target eps 1 s-x eps 1 s))
    ((x_continuous eps 0).add (x_continuous eps 1))
    ((x_drift_integrable eps 0 le_rfl ht).add (x_drift_integrable eps 1 le_rfl ht))
    (by
      intro s hs
      rw [intervalIntegral.integral_add (x_drift_integrable eps 0 hs.1 hs.2)
        (x_drift_integrable eps 1 hs.1 hs.2)]
      linarith [x_increment eps 0 hs.1 hs.2,x_increment eps 1 hs.1 hs.2])
    (by rw [initial_x,initial_x]; norm_num)
    (fun s _ hp ↦ by linarith [target_total eps s])
  exact hh

theorem x_lower_decay (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    (3/10)*Real.exp (-t) ≤ x eps i t := by
  let H : ℝ≥0 := ⟨t,ht⟩
  have hh := (learningReference_activity_bounds (ref eps H) i
    (c := 0) le_rfl ht le_rfl).1 (by
      intro s hs
      rw [ref_target eps H i ⟨hs.1.le,hs.2⟩]
      exact (target_bounds eps i s).1)
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨ht,le_rfl⟩,
    ResponsivePerturbation.reference_state _ rfl H 0 ⟨le_rfl,ht⟩,data_nu] at hh
  change referenceActivity 1 0 (x eps i 0) (t-0) ≤ x eps i t at hh
  simpa only [initial_x,referenceActivity,sub_zero,zero_add,one_mul,neg_mul] using hh

theorem r_deriv (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (r eps i) (x eps i t-r eps i t) t := by
  have hh := (physicalGlobal_trace_derivative (R eps) t ht.le i ()).hasDerivAt (Ici_mem_nhds ht)
  rw [data_rate,one_mul] at hh
  exact hh

theorem r_lower_decay (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    (3/10)*Real.exp (-t) ≤ r eps i t := by
  let model := fun s : ℝ ↦ (3/10)*Real.exp (-s)
  have hd (s : ℝ) : HasDerivAt model (0-model s) s := by
    convert ((hasDerivAt_neg s).exp).const_mul (3/10) using 1
    dsimp [model]
    ring
  exact ReflectedLinear.trace_order ht model (r eps i) (fun _ ↦ 0) (x eps i)
    (by dsimp [model]; fun_prop) (r_continuous eps i).continuousOn
    (fun s _ ↦ hd s) (fun s hs ↦ r_deriv eps i hs.1)
    (fun s _ ↦ x_nonnegative eps i s) (by simp [model,initial_r])

theorem early_lower (eps : ℝ) (i : Fin 2) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1 / 10) :
    27/100 ≤ x eps i t ∧ 27/100 ≤ r eps i t := by
  have he := Real.add_one_le_exp (-t)
  have hx := x_lower_decay eps i ht
  have hr := r_lower_decay eps i ht
  constructor <;> linarith

theorem early_plateau (eps : ℝ) (i : Fin 2) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1 / 10) : actualPresence (R eps) i t=10 := by
  apply Holding.presence_plateau
  have hr := (early_lower eps i ht ht1).2
  change 1 ≤ 10*r eps i t
  linarith

end
end MindFormal.A695LearningValue.Helpful
