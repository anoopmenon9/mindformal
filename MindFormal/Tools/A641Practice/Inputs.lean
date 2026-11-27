import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section

theorem share_difference {P dP J dJ : ℝ} (hP : P ≠ 0) (hP' : P+dP ≠ 0) :
    (J+dJ)/(P+dP)-J/P = (P*dJ-J*dP)/(P*(P+dP)) := by
  field_simp
  ring

theorem own_share_difference {P J dJ : ℝ} (hP : P ≠ 0) (hP' : P+dJ ≠ 0) :
    (J+dJ)/(P+dJ)-J/P = dJ*(P-J)/(P*(P+dJ)) := by
  rw [share_difference hP hP']
  congr 1
  ring

theorem rival_share_difference {P J dP : ℝ} (hP : P ≠ 0) (hP' : P+dP ≠ 0) :
    J/(P+dP)-J/P = -(J*dP)/(P*(P+dP)) := by
  convert share_difference (J := J) (dJ := 0) hP hP' using 1 <;> simp

theorem clipped_strict_increase (a b : ℝ) :
    max a 0 < max b 0 ↔ a < b ∧ 0 < b := by
  constructor
  · intro h
    have hb : 0 < b := by
      by_contra hn
      rw [max_eq_right (le_of_not_gt hn)] at h
      exact (not_lt_of_ge (le_max_right a 0)) h
    rw [max_eq_left hb.le] at h
    exact ⟨(le_max_left a 0).trans_lt h,hb⟩
  · rintro ⟨hab,hb⟩
    rw [max_eq_left hb.le]
    exact max_lt hab hb

theorem unclamped_residue_gap (required rest r : ℝ) :
    (required-rest+r)-(required-rest-r) = 2*r := by ring

theorem clamped_residue_gap {required rest r : ℝ} (hr : 0 ≤ r) :
    0 ≤ max (required-rest+r) 0-max (required-rest-r) 0 ∧
      max (required-rest+r) 0-max (required-rest-r) 0 ≤ 2*r := by
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · have h := max_le_max_right 0 (show required-rest+r ≤ required-rest-r+2*r by ring_nf; rfl)
    have h' : max (required-rest-r+2*r) 0 ≤ max (required-rest-r) 0+2*r := by
      apply max_le
      · linarith [le_max_left (required-rest-r) 0]
      · linarith [le_max_right (required-rest-r) 0]
    linarith

theorem negative_weight_gap (required rest r a da : ℝ) :
    (required-rest+(a+da)*r)-(required-rest+a*r) = da*r := by ring

theorem positive_weight_gap (required rest r a da : ℝ) :
    (required-rest-(a+da)*r)-(required-rest-a*r) = -(da*r) := by ring

theorem affine_margin (J P w L z θ : ℝ) :
    (J+w*z)-θ*(P+L*z) = (J-θ*P)+(w-θ*L)*z := by ring

theorem affine_no_entry {J P w L z θ : ℝ}
    (hstart : J-θ*P < 0) (hslope : w ≤ θ*L) (hz : 0 ≤ z) :
    J+w*z-θ*(P+L*z) < 0 := by
  rw [affine_margin]
  exact add_neg_of_neg_of_nonpos hstart (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz)

theorem affine_entry_threshold {J P w L z θ : ℝ} (hslope : θ*L < w) :
    0 ≤ J+w*z-θ*(P+L*z) ↔ (θ*P-J)/(w-θ*L) ≤ z := by
  rw [div_le_iff₀ (sub_pos.mpr hslope), affine_margin]
  constructor <;> intro h <;> nlinarith

theorem affine_old_preserved {J P w L z θ : ℝ}
    (hstart : 0 ≤ J-θ*P) (hslope : θ*L ≤ w) (hz : 0 ≤ z) :
    0 ≤ J+w*z-θ*(P+L*z) := by
  rw [affine_margin]
  exact add_nonneg hstart (mul_nonneg (sub_nonneg.mpr hslope) hz)

theorem affine_share_derivative {J P w L z : ℝ} (hP : P+L*z ≠ 0) :
    HasDerivAt (fun z ↦ (J+w*z)/(P+L*z)) ((w*P-L*J)/(P+L*z)^2) z := by
  convert (((hasDerivAt_id z).const_mul w).const_add J).div
    (((hasDerivAt_id z).const_mul L).const_add P) hP using 1
  · ext x
    rfl
  · dsimp only [id_eq]
    congr 1
    ring

theorem background_requirement_direction {θ Q Q' : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hQ : Q ≤ Q') :
    θ/(1-θ)*Q ≤ θ/(1-θ)*Q' :=
  mul_le_mul_of_nonneg_left hQ (div_nonneg hθ (by linarith))

theorem threshold_requirement_direction {θ θ' Q : ℝ}
    (hθ : θ ≤ θ') (hθ1 : θ' < 1) (hQ : 0 ≤ Q) :
    θ/(1-θ)*Q ≤ θ'/(1-θ')*Q := by
  apply mul_le_mul_of_nonneg_right _ hQ
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end
end MindFormal.A641Practice
