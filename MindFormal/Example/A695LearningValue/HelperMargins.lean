import MindFormal.Example.A695LearningValue.HelperDynamics

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set OverlapSource
open scoped Topology BigOperators

theorem helper_exp_two : Real.exp (-2) < (1 / 6 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  rw [← one_div]
  apply (div_lt_iff₀ (Real.exp_pos 2)).2
  linarith

theorem helper_exp_three : Real.exp (-3) < (1 / 16 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  rw [← one_div]
  apply (div_lt_iff₀ (Real.exp_pos 3)).2
  linarith

theorem helper_exp_five : Real.exp (-5) < (7 / 1000 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 11
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  rw [← one_div]
  apply (div_lt_iff₀ (Real.exp_pos 5)).2
  linarith

def helperDFence (t : ℝ) : ℝ := (3 / 25) * (1 - Real.exp (-t))

theorem helper_D_fence_derivative (t : ℝ) :
    HasDerivAt helperDFence ((3 / 25) * Real.exp (-t)) t := by
  have hh := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp).const_mul (3 / 25 : ℝ))
  convert hh using 1
  · rfl
  · ring

theorem helper_D_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (H - (helperCut : ℝ))) :
    helperDFence t ≤ helperPostFlow true t 2 := by
  suffices hh : -helperPostFlow true t 2 ≤ -helperDFence t by linarith
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s ↦ -helperPostFlow true s 2)
    (f' := fun s ↦ -(heldTarget helperBank (helperRetention true) (helperPostFlow true s) 2 -
      helperPostFlow true s 2))
    (a := 0) (b := H - (helperCut : ℝ)) (B := fun s ↦ -helperDFence s)
    (B' := fun s ↦ -((3 / 25) * Real.exp (-s)))
    (by have hc := helper_post_flow_continuous true; fun_prop)
    (fun s hs ↦ (helper_post_flow_derivative true 2 hs).neg)
    (by norm_num [helper_post_flow_initial, helperDFence])
    (fun s ↦ (helper_D_fence_derivative s).neg) _ ht
  intro s hs heq
  have hp : 0 < 2 + 8 * helperPostFlow true s 2 := by
    linarith [helper_post_flow_nonnegative true s 2]
  have hb : helperPostFlow true s 2 ≤ 3 / 25 := by
    unfold helperDFence at heq
    nlinarith [Real.exp_pos (-s)]
  have hh : (3 / 25 : ℝ) < heldTarget helperBank (helperRetention true) (helperPostFlow true s) 2 := by
    rw [helper_dual_D_target ⟨hs.1, hs.2.le⟩]
    have hdiv : (3 / 20 : ℝ) < (1 / 2) / (2 + 8 * helperPostFlow true s 2) :=
      (lt_div_iff₀ hp).2 (by linarith)
    linarith
  unfold helperDFence at heq
  linarith

theorem helper_D_after_two {t : ℝ}
    (ht : t ∈ Icc (2 : ℝ) (H - (helperCut : ℝ))) :
    1 / 10 < helperPostFlow true t 2 := by
  have hh := helper_D_lower (t := t) ⟨by linarith [ht.1], ht.2⟩
  have he := Real.exp_le_exp.mpr (neg_le_neg ht.1)
  unfold helperDFence at hh
  linarith [helper_exp_two]

theorem helper_T_target_after_two (i : Fin 18) (hi : i.val < 2) {t : ℝ}
    (ht : t ∈ Icc (2 : ℝ) (H - (helperCut : ℝ))) :
    79 / 700 < heldTarget helperBank (helperRetention true) (helperPostFlow true t) i := by
  rw [helper_dual_T_target _ (helper_post_flow_nonnegative true t 2)
    (helper_post_flow_nonnegative true t 3) i hi, ← helper_post_flow_D_equal true t]
  have hd := helper_D_after_two ht
  have hp : 0 < 2 + 4 * (helperPostFlow true t 2 + helperPostFlow true t 2) := by linarith
  have hdiv : (1 / 7 : ℝ) < 2 * (helperPostFlow true t 2 + helperPostFlow true t 2) /
      (2 + 4 * (helperPostFlow true t 2 + helperPostFlow true t 2)) :=
    (lt_div_iff₀ hp).2 (by linarith)
  exact lt_of_lt_of_le (by linarith : (79 / 700 : ℝ) < _ - 3 / 100) (le_max_left _ _)

def helperTFence (t : ℝ) : ℝ := (79 / 700) * (1 - Real.exp (-(t - 2)))

theorem helper_T_fence_derivative (t : ℝ) :
    HasDerivAt helperTFence ((79 / 700) * Real.exp (-(t - 2))) t := by
  have hh := (((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id t).sub_const 2).neg.exp)).const_mul (79 / 700 : ℝ))
  convert hh using 1
  · rfl
  · dsimp only [Pi.neg_apply, Pi.sub_apply, id_eq]
    congr 1
    ring

theorem helper_T_lower (i : Fin 18) (hi : i.val < 2) {t : ℝ}
    (ht : t ∈ Icc (2 : ℝ) (H - (helperCut : ℝ))) :
    helperTFence t ≤ helperPostFlow true t i := by
  suffices hh : -helperPostFlow true t i ≤ -helperTFence t by linarith
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s ↦ -helperPostFlow true s i)
    (f' := fun s ↦ -(heldTarget helperBank (helperRetention true) (helperPostFlow true s) i -
      helperPostFlow true s i))
    (a := 2) (b := H - (helperCut : ℝ)) (B := fun s ↦ -helperTFence s)
    (B' := fun s ↦ -((79 / 700) * Real.exp (-(s - 2))))
    (by have hc := helper_post_flow_continuous true; fun_prop)
    (fun s hs ↦ (helper_post_flow_derivative true i ⟨by linarith [hs.1], hs.2⟩).neg)
    (by simpa [helperTFence] using neg_nonpos.mpr (helper_post_flow_nonnegative true 2 i))
    (fun s ↦ (helper_T_fence_derivative s).neg) _ ht
  intro s hs heq
  have hh := helper_T_target_after_two i hi ⟨hs.1, hs.2.le⟩
  unfold helperTFence at heq
  linarith

theorem helper_dual_read (i : Fin 18) (hi : i.val < 2) :
    21 / 200 < helperPostFlow true 5 i := by
  have hh := helper_T_lower i hi (t := 5) (by norm_num [H, helperCut])
  norm_num [helperTFence] at hh
  linarith [helper_exp_three]

theorem helper_alone_quiet (i : Fin 18) (hi : 2 ≤ i.val)
    (t : HorizonTime (H - (helperCut : ℝ))) : helperPost false t i = 0 := by
  rw [helper_post_response false i, helper_post_initial]
  have hnot : ¬ i.val < 2 := not_lt.mpr hi
  rw [ite_eq_right hnot]
  have hq : (fun s ↦ heldTarget helperBank (helperRetention false) (helperPostFlow false s) i) =
      fun _ ↦ (0 : ℝ) := by
    funext s
    norm_num [heldTarget, normalizedTarget, helper_raw, helperRetention, hnot, gate]
  change ReflectedLinear.response (fun s ↦ heldTarget helperBank (helperRetention false)
    (helperPostFlow false s) i) 0 t = 0
  rw [hq]
  simp [ReflectedLinear.response]

theorem helper_alone_flow_quiet (i : Fin 18) (hi : 2 ≤ i.val) (s : ℝ) :
    helperPostFlow false s i = 0 :=
  helper_alone_quiet i hi (projIcc 0 _ (by norm_num [H, helperCut]) s)

theorem helper_alone_active (i : Fin 18) (hi : i.val < 2)
    (t : HorizonTime (H - (helperCut : ℝ))) :
    helperPost false t i = (91 / 300) * (1 - Real.exp (-2)) * Real.exp (-(t : ℝ)) := by
  rw [helper_post_response false i, helper_post_initial, ite_eq_left hi]
  have hq : (fun s ↦ heldTarget helperBank (helperRetention false) (helperPostFlow false s) i) =
      fun _ ↦ (0 : ℝ) := by
    funext s
    norm_num [heldTarget, normalizedTarget, helper_raw, helperRetention,
      helper_alone_flow_quiet 2 (by decide), helper_alone_flow_quiet 3 (by decide), gate]
  change ReflectedLinear.response (fun s ↦ heldTarget helperBank (helperRetention false)
    (helperPostFlow false s) i) ((91 / 300) * (1 - Real.exp (-2))) t = _
  rw [hq]
  simp [ReflectedLinear.response, mul_comm]

theorem helper_alone_read (i : Fin 18) (hi : i.val < 2) :
    helperPostFlow false 5 i < 7 / 2000 := by
  have he : helperPostFlow false 5 i = (91 / 300) * (1 - Real.exp (-2)) * Real.exp (-5) :=
    by
      rw [show helperPostFlow false 5 = helperPost false ⟨5, by norm_num [H, helperCut]⟩ from
        Set.IccExtend_val (by norm_num [H, helperCut]) (helperPost false) ⟨5, by norm_num [H, helperCut]⟩]
      exact helper_alone_active i hi ⟨5, by norm_num [H, helperCut]⟩
  rw [he]
  have h0 := Real.exp_pos (-5)
  have h1 := Real.exp_pos (-2)
  nlinarith [helper_exp_five]

end
end MindFormal.A695LearningValue
