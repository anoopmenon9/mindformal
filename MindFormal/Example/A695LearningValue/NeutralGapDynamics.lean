import MindFormal.Example.A695LearningValue.NeutralGap

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem target_integrable (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (target eps winner a i) volume 0 t := by
  let H : ℝ≥0 := ⟨t,ht⟩
  have hh := learningReference_target_integrable (ref eps winner a H) i
  apply hh.congr
  intro s hs
  change s ∈ uIoc 0 t at hs
  rw [uIoc_of_le ht] at hs
  exact ref_target eps winner a H i ⟨hs.1.le,hs.2⟩

theorem x_convolution (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : 0 ≤ t) :
    x eps winner a i t = Real.exp (-t)*x eps winner a i 0+
      ∫ s in (0:ℝ)..t,Real.exp (-(t-s))*target eps winner a i s := by
  let H : ℝ≥0 := ⟨t,ht⟩
  have hh := learningReference_activity_shift (ref eps winner a H) i le_rfl ht le_rfl
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨ht,le_rfl⟩,
    ResponsivePerturbation.reference_state _ rfl H 0 ⟨le_rfl,ht⟩,data_nu] at hh
  have he : (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*(ref eps winner a H).target i s) =
      ∫ s in (0:ℝ)..t,Real.exp (-(t-s))*target eps winner a i s := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    dsimp only
    rw [ref_target eps winner a H i ⟨hs.1.le,hs.2.le⟩]
  norm_num only [sub_zero,one_mul,neg_one_mul] at hh
  rw [he] at hh
  exact hh

theorem x_pair_lower (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : 0 ≤ t) (ht3 : t ≤ 3) :
    (a:ℝ)*Real.exp (-t)+(91/510)*(1-Real.exp (-t)) ≤
      x eps winner a winner t-x eps winner a other t := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-(t-s))) := by fun_prop
  have hi0 := (target_integrable eps winner a winner ht).continuousOn_mul hc.continuousOn
  have hi1 := (target_integrable eps winner a other ht).continuousOn_mul hc.continuousOn
  have hir : IntervalIntegrable (fun s ↦ Real.exp (-(t-s))*
      (target eps winner a winner s-target eps winner a other s)) volume 0 t := by
    convert hi0.sub hi1 using 1
    ext s
    ring
  have him := intervalIntegral.integral_mono_on_of_le_Ioo ht
    ((hc.mul continuous_const).intervalIntegrable 0 t) hir (by
      intro s hs
      exact mul_le_mul_of_nonneg_left
        (target_gap eps winner a ha hzero other hne hs.1.le (hs.2.trans_le ht3))
        (Real.exp_pos _).le)
  have he := exp_decay_integral 1 0 t
  norm_num only [one_mul,neg_one_mul,sub_zero] at he
  dsimp only [Pi.mul_apply] at him
  rw [intervalIntegral.integral_mul_const,he] at him
  have hsplit : (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*
      (target eps winner a winner s-target eps winner a other s)) =
      (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*target eps winner a winner s)-
        ∫ s in (0:ℝ)..t,Real.exp (-(t-s))*target eps winner a other s := by
    rw [← intervalIntegral.integral_sub hi0 hi1]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [hsplit] at him
  rw [x_convolution eps winner a winner ht,x_convolution eps winner a other ht,
    initial_x,initial_x,ite_eq_left rfl,ite_eq_right hne]
  linarith

theorem r_derivative (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (r eps winner a i) (x eps winner a i t-r eps winner a i t) t := by
  have hh := (physicalGlobal_trace_derivative (R eps winner a) t ht.le i ())
    |>.hasDerivAt (Ici_mem_nhds ht)
  rw [data_rate,one_mul] at hh
  exact hh

theorem r_pair_lower (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : 0 ≤ t) (ht3 : t ≤ 3) :
    (a:ℝ)*t*Real.exp (-t)+(91/510)*(1-(1+t)*Real.exp (-t)) ≤
      r eps winner a winner t-r eps winner a other t := by
  have hm := ReflectedLinear.trace_order ht
    (ReflectedLinear.settlingTrace (91/510) a 0)
    (fun s ↦ r eps winner a winner s-r eps winner a other s)
    (ReflectedLinear.settlingActivity (91/510) a)
    (fun s ↦ x eps winner a winner s-x eps winner a other s)
    (by unfold ReflectedLinear.settlingTrace; fun_prop)
    ((r_continuous eps winner a winner).sub (r_continuous eps winner a other)).continuousOn
    (fun s _ ↦ ReflectedLinear.settling_trace_derivative _ _ _ s)
    (by
      intro s hs
      convert (r_derivative eps winner a winner hs.1).sub
        (r_derivative eps winner a other hs.1) using 1
      ring)
    (by
      intro s hs
      have hh := x_pair_lower eps winner a ha hzero other hne hs.1.le (hs.2.le.trans ht3)
      dsimp [ReflectedLinear.settlingActivity]
      linarith)
    (by rw [ReflectedLinear.settling_trace_zero,initial_r,initial_r]; norm_num)
  dsimp [ReflectedLinear.settlingTrace] at hm
  nlinarith

theorem x_linear_upper (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : x eps winner a i t ≤ (a:ℝ)+t := by
  let H : ℝ≥0 := ⟨t,ht⟩
  have hh := (learningReference_activity_bounds (ref eps winner a H) i
    (c := 1) le_rfl ht le_rfl).2 (by
      intro s hs
      rw [ref_target eps winner a H i ⟨hs.1.le,hs.2⟩]
      exact (target_bounds eps winner a i s).2.trans (by norm_num))
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨ht,le_rfl⟩,
    ResponsivePerturbation.reference_state _ rfl H 0 ⟨le_rfl,ht⟩,data_nu] at hh
  have h0 := x_bounds eps winner a ha i (t := 0) le_rfl
  have h0a : x eps winner a i 0 ≤ a := by
    rw [initial_x]
    split_ifs <;> simp_all
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 := Real.add_one_le_exp (-t)
  change x eps winner a i t ≤ referenceActivity 1 1 (x eps winner a i 0) (t-0) at hh
  dsimp [referenceActivity] at hh
  norm_num only [sub_zero,neg_mul,one_mul] at hh
  have hp := mul_nonneg h0.1 (sub_nonneg.mpr he1)
  nlinarith

theorem r_quadratic_upper (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : r eps winner a i t ≤ (a:ℝ)*t+t^2/2 := by
  let z : ℝ → ℝ := fun s ↦ (a:ℝ)*s+s^2/2
  have hz (s : ℝ) : HasDerivAt z ((a:ℝ)+s) s := by
    convert ((hasDerivAt_id s).const_mul (a:ℝ)).add
      (((hasDerivAt_id s).pow 2).div_const 2) using 1
    all_goals first | ext u | skip
    all_goals simp only [z,Pi.add_apply,Pi.pow_apply,id_eq]
    all_goals ring
  have hm := ReflectedLinear.trace_order ht (r eps winner a i) z (x eps winner a i)
    (fun s ↦ (a:ℝ)+s+z s) (r_continuous eps winner a i).continuousOn
    (by dsimp [z]; fun_prop) (fun s hs ↦ r_derivative eps winner a i hs.1)
    (fun s _ ↦ by convert hz s using 1; ring)
    (by
      intro s hs
      have hh := x_linear_upper eps winner a ha i hs.1.le
      have hs0 : 0 ≤ s := hs.1.le
      have hz0 : 0 ≤ z s := by dsimp [z]; positivity
      linarith)
    (by rw [initial_r]; simp [z])
  exact hm

end
end MindFormal.A695LearningValue.Neutral
