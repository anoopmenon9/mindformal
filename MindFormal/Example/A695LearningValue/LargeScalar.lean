import MindFormal.Example.A695LearningValue.LargeValueBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem sum_pair (f : Fin 2 → ℝ) (winner other : Fin 2) (hne : other ≠ winner) :
    ∑ i, f i = f winner+f other := by
  fin_cases winner <;> fin_cases other <;> simp_all [Fin.sum_univ_two,add_comm]

theorem v_derivative (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (v eps winner a i) (vd eps winner a i t) t := by
  have hc := vd_continuous eps winner a i
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds ht] with s hs
  have hh := v_increment eps winner a i le_rfl hs
  simpa only [initial_v,sub_zero] using hh

theorem other_value_zero (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (other : Fin 2) (hne : other ≠ winner)
    {t : ℝ} (ht : 0 ≤ t) (hlo : t ≤ switchTime) : v eps winner a other t = 0 := by
  have hi := v_increment eps winner a other le_rfl ht
  rw [initial_v,sub_zero] at hi
  rw [hi]
  calc
    _ = ∫ _s in (0:ℝ)..t,(0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro s hs
      dsimp only [vd]
      rw [other_trace_zero eps winner a ha hzero other hne hs.1.le (hs.2.le.trans hlo)]
      norm_num [cap]
    _ = 0 := intervalIntegral.integral_zero

theorem residual_window_upper (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 2) :
    residual eps winner a t ≤ Real.exp (51/250000:ℝ) := by
  have he := (abs_le.mp (residual_error eps winner a ha ht.1)).2
  have hv := value_bound eps winner a ha ht.1
  have hx : Real.exp ((51/500000)*t) ≤ Real.exp (51/250000:ℝ) :=
    Real.exp_le_exp.mpr (by linarith [ht.2])
  nlinarith

theorem initial_value_window (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (i : Fin 2) :
    0 ≤ v eps winner a i 2 ∧ v eps winner a i 2 < 2001/100000000 := by
  have hi := v_increment eps winner a i (s := 0) (t := 2) le_rfl (by norm_num)
  rw [initial_v,sub_zero] at hi
  have hd (s : ℝ) (hs : s ∈ Icc 0 2) :
      0 ≤ vd eps winner a i s ∧
        vd eps winner a i s ≤ (1/100000)*Real.exp (51/250000:ℝ) := by
    have hc := presence_bounds eps winner a i s
    have hr := (surprise_window eps winner a ha hs).1
    have hu := residual_window_upper eps winner a ha hs
    unfold vd
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) hc.1) (by linarith)
    · have hh := mul_le_mul hc.2 hu (by linarith : 0 ≤ residual eps winner a s)
        (by norm_num : (0:ℝ) ≤ 1/10)
      nlinarith
  constructor
  · rw [hi]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun s hs ↦ (hd s hs).1)
  · have hb := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 2)
      ((vd_continuous eps winner a i).intervalIntegrable 0 2)
      (intervalIntegrable_const (c := (1/100000)*Real.exp (51/250000:ℝ)))
      (fun s hs ↦ (hd s hs).2)
    rw [← hi,intervalIntegral.integral_const] at hb
    norm_num only [sub_zero,smul_eq_mul] at hb
    nlinarith [exp_value_window]

theorem residual_scalar (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ}
    (ht : 2 ≤ t) (hlo : t ≤ switchTime) :
    residual eps winner a t = 1-v eps winner a winner t/10 := by
  have hs := winner_saturated eps winner a ha hzero ht
  have hro := other_trace_zero eps winner a ha hzero other hne (by linarith) hlo
  have hxo := other_activity_zero eps winner a ha hzero other hne (by linarith) hlo
  unfold residual
  rw [sum_pair _ winner other hne]
  simp only [creditRate,hs.1,hs.2,zero_mul,hro,hxo,sub_self,mul_zero]
  norm_num [cap]
  ring

theorem vd_scalar (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ}
    (ht : 2 ≤ t) (hlo : t ≤ switchTime) :
    vd eps winner a winner t = (1/100000)*(1-v eps winner a winner t/10) := by
  rw [vd,(winner_saturated eps winner a ha hzero ht).1,
    residual_scalar eps winner a ha hzero other hne ht hlo]
  ring

theorem scalar_solution (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) {t : ℝ}
    (ht : 2 ≤ t) (hlo : t ≤ switchTime) :
    v eps winner a winner t =
      10+(v eps winner a winner 2-10)*Real.exp (-(t-2)/1000000) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp ((s-2)/1000000)*(v eps winner a winner s-10)
  have hc : Continuous f := by
    exact (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).div_const 1000000)).mul
      ((v_continuous eps winner a winner).sub continuous_const)
  have hd (s : ℝ) (hs : s ∈ Ico 2 t) : HasDerivWithinAt f 0 (Ici s) s := by
    have hv := v_derivative eps winner a winner (by linarith [hs.1] : 0 < s)
    have he := (((hasDerivAt_id s).sub_const 2).div_const 1000000).exp
    apply HasDerivAt.hasDerivWithinAt
    convert he.mul (hv.sub_const 10) using 1
    · rfl
    · rw [vd_scalar eps winner a ha hzero other hne hs.1 (hs.2.le.trans hlo)]
      simp only [id_eq]
      ring
  have hh := constant_of_has_deriv_right_zero hc.continuousOn hd t ⟨ht,le_rfl⟩
  have he : Real.exp (-(t-2)/1000000) = (Real.exp ((t-2)/1000000))⁻¹ := by
    rw [show -(t-2)/1000000 = -((t-2)/1000000) by ring,Real.exp_neg]
  dsimp [f] at hh
  norm_num only [sub_self,zero_div,Real.exp_zero,one_mul] at hh
  rw [he]
  field_simp
  nlinarith

theorem at_switch (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (other : Fin 2) (hne : other ≠ winner) :
    v eps winner a winner switchTime = 5+v eps winner a winner 2/2 ∧
      v eps winner a other switchTime = 0 := by
  have hs := scalar_solution eps winner a ha hzero other hne switchTime_ge_two le_rfl
  have he : Real.exp (-(switchTime-2)/1000000) = (1/2:ℝ) := by
    rw [show -(switchTime-2)/1000000 = -Real.log 2 by dsimp [switchTime]; ring,
      Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  refine ⟨?_,other_value_zero eps winner a ha hzero other hne
    (by linarith [switchTime_ge_two]) le_rfl⟩
  rw [he] at hs
  linarith

end
end MindFormal.A695LearningValue.Large
