import MindFormal.Example.Overlap.PoolReduction
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! A quantitative lower fence proves entry into P>3.5 by time one and
keeps that region through the entire constant-cue reference horizon. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set

def entryFence (t : ℝ) : ℝ := (3/10)*(1-Real.exp (-(3/2)*t))

theorem entry_fence_derivative (t : ℝ) :
    HasDerivAt entryFence ((9/20)*Real.exp (-(3/2)*t)) t := by
  have he := ((hasDerivAt_id t).const_mul (-(3/2 : ℝ))).exp
  convert (((hasDerivAt_const t (1 : ℝ)).sub he).const_mul (3/10 : ℝ)) using 1 <;>
    first | rfl | (simp only [id_eq]; ring)

theorem source_x_growth (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    entryFence t ≤ sourceX d A t := by
  have hc : ContinuousOn (fun s ↦ -sourceX d A s) (Icc 0 H) :=
    (source_x_continuous d A).continuousOn.neg
  suffices h : -sourceX d A t ≤ -entryFence t by linarith
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s ↦ -sourceX d A s)
    (f' := fun s ↦ -((A+11/10)/sourcePool d A s-3/25+
      (∑ h : Fin 4, nineTarget (nineCue d A) (nineFlow (nineCue d A) s) (nineAssociate h))-
        sourceX d A s))
    (a := 0) (b := H) (B := fun s ↦ -entryFence s)
    (B' := fun s ↦ -((9/20)*Real.exp (-(3/2)*s))) hc
    (fun s hs ↦ (source_x_derivative d hd hA hs).neg)
    (by norm_num [source_x_initial,entryFence])
    (fun s ↦ (entry_fence_derivative s).neg) _ ht
  intro s hs heq
  have hx := source_x_nonnegative d A s
  have hxe : sourceX d A s = entryFence s := by linarith
  have hb : sourceX d A s < 3/10 := by
    rw [hxe]
    unfold entryFence
    nlinarith [Real.exp_pos (-(3/2)*s)]
  have he : Real.exp (-(3/2)*s) = 1-(10/3)*sourceX d A s := by
    rw [hxe]
    unfold entryFence
    ring
  have hp := source_pool_positive d A s
  have hP := source_pool_exact d hd hA ⟨hs.1,hs.2.le⟩
  have hP' : sourcePool d A s ≤ 317/100+2*sourceX d A s := by linarith [hA.2]
  have hterm : 0 ≤ 57/100-sourceX d A s/2 := by linarith
  have hprod := mul_le_mul_of_nonneg_left hP' hterm
  have hratio : 57/100-sourceX d A s/2 < (A+11/10)/sourcePool d A s := by
    apply (lt_div_iff₀ hp).mpr
    nlinarith [sq_nonneg (sourceX d A s),hA.1]
  have hz := source_associate_target_nonnegative d A s
  rw [he]
  linarith

theorem exp_neg_three_halves_lt : Real.exp (-(3/2 : ℝ)) < 1/4 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/2) 4
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg,inv_eq_one_div]
  apply (div_lt_iff₀ (Real.exp_pos (3/2 : ℝ))).mpr
  linarith

theorem source_pool_after_one (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (1 : ℝ) H) :
    7/2 < sourcePool d A t := by
  have ht' : t ∈ Icc (0 : ℝ) H := ⟨by linarith [ht.1],ht.2⟩
  have hg := source_x_growth d hd hA ht'
  have hP := source_pool_exact d hd hA ht'
  have he : Real.exp (-(3/2)*t) < 1/4 :=
    (Real.exp_le_exp.mpr (by linarith [ht.1] : -(3/2 : ℝ)*t ≤ -(3/2))).trans_lt
      exp_neg_three_halves_lt
  unfold entryFence at hg
  linarith [hA.1]

end
end MindFormal.OverlapSource
