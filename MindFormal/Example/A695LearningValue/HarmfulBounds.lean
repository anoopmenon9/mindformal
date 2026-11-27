import MindFormal.Example.A695LearningValue.HarmfulPrimitives
import MindFormal.Run.A695LearningValue.ZeroReference
import MindFormal.Tools.A695LearningValue.IntegralBarrier
import MindFormal.Tools.ReflectedLinear.Trace

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem sum_three (f : Fin 3 → ℝ) : ∑ i,f i = f 0+f 1+f 2 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  change f 0+(f 1+f 2)=_
  ring

theorem start_bounds (ρ : SmallPause) (i : Fin 3) :
    3/40 ≤ startActivity ρ i ∧ startActivity ρ i ≤ 1/2 := by
  have he : 1 ≤ Real.exp (ρ:ℝ) := Real.one_le_exp ρ.property.1.le
  have hp : 0 < Real.exp (ρ:ℝ)+1 := by linarith [Real.exp_pos (ρ:ℝ)]
  unfold startActivity
  split_ifs
  · norm_num
  · unfold itemStart trough
    rw [← mul_div_assoc]
    constructor
    · apply (le_div_iff₀ hp).mpr
      linarith
    · apply (div_le_iff₀ hp).mpr
      linarith

theorem x_continuous (eps : ℝ) (ρ : SmallPause) (i : Fin 3) : Continuous (x eps ρ i) := by
  unfold x mindActivity
  exact (continuous_apply (.inr (.inl i))).comp (R eps ρ).state.continuous
theorem r_continuous (eps : ℝ) (ρ : SmallPause) (i : Fin 3) : Continuous (r eps ρ i) := by
  unfold r mindTrace
  exact (continuous_apply (.inr (.inr (.inr (i,()))))).comp (R eps ρ).state.continuous
theorem w_continuous (eps : ℝ) (ρ : SmallPause) (i j : Fin 3) : Continuous (w eps ρ i j) := by
  unfold w mindRelation
  exact (continuous_apply (.inl (i,j))).comp (R eps ρ).state.continuous

theorem x_nonnegative (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (t : ℝ) : 0 ≤ x eps ρ i t :=
  ((R eps ρ).realPath t).property.1 i
theorem r_nonnegative (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (t : ℝ) : 0 ≤ r eps ρ i t :=
  ((R eps ρ).realPath t).property.2 i ()

theorem target_bounds (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (t : ℝ) :
    0 ≤ target eps ρ i t ∧ target eps ρ i t < 19/20 := by
  have hh := assembledTarget_bounds (R eps ρ).data ((R eps ρ).input t)
    ((R eps ρ).pulse t) ((R eps ρ).state t) i
  simpa only [data_sigma,data_g,target,show (1:ℝ)-1/20=19/20 by norm_num] using hh

theorem x_drift_integrable (eps : ℝ) (ρ : SmallPause) (i : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun z ↦ target eps ρ i z-x eps ρ i z) volume s t := by
  have hh := physicalGlobal_drift_coordinate_integrable (R eps ρ) (.inr (.inl i)) hs hst
  change IntervalIntegrable (fun z ↦ (R eps ρ).data.activity.ν *
    (normalizedTarget (R eps ρ).data.activity.σ (R eps ρ).data.activity.g
      (assembledInputs (R eps ρ).data ((R eps ρ).input z) ((R eps ρ).pulse z)
        ((R eps ρ).state z)) i-x eps ρ i z)) volume s t at hh
  simpa only [data_nu,data_sigma,data_g,one_mul,target] using hh

theorem x_increment (eps : ℝ) (ρ : SmallPause) (i : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    x eps ρ i t-x eps ρ i s=∫ z in s..t,target eps ρ i z-x eps ρ i z := by
  have hh := zeroReference_increment (R eps ρ) rfl hs hst (.inr (.inl i))
  change x eps ρ i t-x eps ρ i s=∫ z in s..t,(R eps ρ).data.activity.ν *
    (normalizedTarget (R eps ρ).data.activity.σ (R eps ρ).data.activity.g
      (assembledInputs (R eps ρ).data ((R eps ρ).input z) ((R eps ρ).pulse z)
        ((R eps ρ).state z)) i-x eps ρ i z) at hh
  simpa only [data_nu,data_sigma,data_g,one_mul,target] using hh

theorem target_total (eps : ℝ) (ρ : SmallPause) (t : ℝ) :
    target eps ρ 0 t+target eps ρ 1 t+target eps ρ 2 t ≤ 1 := by
  let J := assembledInputs (R eps ρ).data ((R eps ρ).input t)
    ((R eps ρ).pulse t) ((R eps ρ).state t)
  have hn (i : Fin 3) : 0 ≤ J i := (R eps ρ).data.transform.nonneg _
  have hp := pool_pos 1 J (by norm_num) hn
  have hb (i : Fin 3) : target eps ρ i t ≤ J i/pool 1 J :=
    max_le (by linarith) (div_nonneg (hn i) hp.le)
  have hs : J 0/pool 1 J+J 1/pool 1 J+J 2/pool 1 J ≤ 1 := by
    rw [← add_div,← add_div]
    apply (div_le_one hp).mpr
    dsimp [pool]
    rw [sum_three]
    linarith
  linarith [hb 0,hb 1,hb 2]

theorem x_total (eps : ℝ) (ρ : SmallPause) {t : ℝ} (ht : 0 ≤ t) :
    x eps ρ 0 t+x eps ρ 1 t+x eps ρ 2 t ≤ 1 := by
  apply integral_upper_from (K := 1) ht
    (fun s ↦ x eps ρ 0 s+x eps ρ 1 s+x eps ρ 2 s)
    (fun s ↦ (target eps ρ 0 s-x eps ρ 0 s)+
      (target eps ρ 1 s-x eps ρ 1 s)+(target eps ρ 2 s-x eps ρ 2 s))
    (((x_continuous eps ρ 0).add (x_continuous eps ρ 1)).add (x_continuous eps ρ 2))
    (((x_drift_integrable eps ρ 0 le_rfl ht).add
      (x_drift_integrable eps ρ 1 le_rfl ht)).add (x_drift_integrable eps ρ 2 le_rfl ht))
  · intro s hs
    rw [intervalIntegral.integral_add
      ((x_drift_integrable eps ρ 0 hs.1 hs.2).add (x_drift_integrable eps ρ 1 hs.1 hs.2))
      (x_drift_integrable eps ρ 2 hs.1 hs.2),
      intervalIntegral.integral_add (x_drift_integrable eps ρ 0 hs.1 hs.2)
        (x_drift_integrable eps ρ 1 hs.1 hs.2)]
    linarith [x_increment eps ρ 0 hs.1 hs.2,x_increment eps ρ 1 hs.1 hs.2,
      x_increment eps ρ 2 hs.1 hs.2]
  · rw [initial_x,initial_x,initial_x]
    have hitem : itemStart ρ ≤ 3/20 := by
      have hp : 0 < Real.exp (ρ:ℝ)+1 := by linarith [Real.exp_pos (ρ:ℝ)]
      unfold itemStart trough
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hp).mpr
      linarith
    norm_num [startActivity]
    linarith
  · intro s _ hs
    linarith [target_total eps ρ s]

theorem x_upper (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    x eps ρ i t ≤ 1 := by
  have hh : x eps ρ i t ≤ ∑ j : Fin 3,x eps ρ j t :=
    Finset.single_le_sum (fun j _ ↦ x_nonnegative eps ρ j t) (Finset.mem_univ i)
  rw [sum_three] at hh
  exact hh.trans (x_total eps ρ ht)

theorem ref_target (eps : ℝ) (ρ : SmallPause) (H : ℝ≥0) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) : (ref eps ρ H).target i t=target eps ρ i t := by
  unfold LearningReference.target
  rw [ResponsivePerturbation.reference_state _ rfl H t ht,
    (ResponsivePerturbation.reference_input_mode _ rfl H t ht).1,
    (ResponsivePerturbation.reference_input_mode _ rfl H t ht).2]
  simp only [data_sigma,data_g,target]

theorem x_lower_decay (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    startActivity ρ i*Real.exp (-t) ≤ x eps ρ i t := by
  let H : ℝ≥0 := ⟨t,ht⟩
  have hh := (learningReference_activity_bounds (ref eps ρ H) i
    (c := 0) le_rfl ht le_rfl).1 (by
      intro s hs
      rw [ref_target eps ρ H i ⟨hs.1.le,hs.2⟩]
      exact (target_bounds eps ρ i s).1)
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨ht,le_rfl⟩,
    ResponsivePerturbation.reference_state _ rfl H 0 ⟨le_rfl,ht⟩,data_nu] at hh
  change referenceActivity 1 0 (x eps ρ i 0) (t-0) ≤ x eps ρ i t at hh
  simpa only [initial_x,referenceActivity,sub_zero,zero_add,one_mul,neg_mul] using hh

theorem r_deriv (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (r eps ρ i) (x eps ρ i t-r eps ρ i t) t := by
  have hh := (physicalGlobal_trace_derivative (R eps ρ) t ht.le i ()).hasDerivAt
    (Ici_mem_nhds ht)
  rw [data_rate,one_mul] at hh
  exact hh

theorem r_lower_decay (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    startActivity ρ i*Real.exp (-t) ≤ r eps ρ i t := by
  let model := fun s : ℝ ↦ startActivity ρ i*Real.exp (-s)
  have hd (s : ℝ) : HasDerivAt model (0-model s) s := by
    convert ((hasDerivAt_neg s).exp).const_mul (startActivity ρ i) using 1
    dsimp [model]
    ring
  exact ReflectedLinear.trace_order ht model (r eps ρ i) (fun _ ↦ 0) (x eps ρ i)
    (by dsimp [model]; fun_prop) (r_continuous eps ρ i).continuousOn
    (fun s _ ↦ hd s) (fun s hs ↦ r_deriv eps ρ i hs.1)
    (fun s _ ↦ x_nonnegative eps ρ i s) (by simp [model,initial_r])

theorem early_lower (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) :
    7/100 ≤ x eps ρ i t ∧ 7/100 ≤ r eps ρ i t := by
  have he := Real.add_one_le_exp (-t)
  have hp := (Real.exp_pos (-t)).le
  have hs := mul_le_mul_of_nonneg_right (start_bounds ρ i).1 hp
  have hx := x_lower_decay eps ρ i ht
  have hr := r_lower_decay eps ρ i ht
  have hρ := ρ.property.2
  constructor <;> nlinarith

theorem early_plateau (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) : actualPresence (R eps ρ) i t=1 := by
  apply Holding.presence_plateau
  have hr := (early_lower eps ρ i ht ht1).2
  change 1 ≤ 100*r eps ρ i t
  linarith

theorem x_start_error (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    |x eps ρ i t-startActivity ρ i| ≤ t := by
  have he := x_increment eps ρ i le_rfl ht
  rw [initial_x] at he
  rw [he]
  have hh := (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun s ↦ target eps ρ i s-x eps ρ i s) ht).trans
    (intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ (1:ℝ)) ht
      (x_drift_integrable eps ρ i le_rfl ht).abs
      intervalIntegrable_const (by
        intro s hs
        rw [abs_le]
        constructor <;> linarith [(target_bounds eps ρ i s).1,(target_bounds eps ρ i s).2,
          x_nonnegative eps ρ i s,x_upper eps ρ i hs.1]))
  simpa using hh

end
end MindFormal.A695LearningValue.Harmful
