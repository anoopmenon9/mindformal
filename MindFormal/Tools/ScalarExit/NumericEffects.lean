import MindFormal.Tools.ScalarExit.NumericScales
import MindFormal.Tools.ScalarExit.NumericTails
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set

set_option maxHeartbeats 2000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward bounds for both asymmetric absorbing probabilities, with the
correct sufficient/necessary orientation. -/
theorem hard_probabilities :
    (50713724/10^8:ℝ) ≤ probability (25/4) (1/50) (-99/500) (101/500) 0 ∧
    probability (25/4) (1/50) (-101/500) (99/500) 0 ≤ 51891153/10^8 := by
  unfold probability
  constructor
  · apply (le_div_iff₀ (scale_pos _ _ (by norm_num))).mpr
    have hn := hard_lower_num.1
    have hd := hard_lower_den.2
    norm_num only [zero_div] at hn hd
    linarith
  · apply (div_le_iff₀ (scale_pos _ _ (by norm_num))).mpr
    have hn := hard_upper_num.2
    have hd := hard_upper_den.1
    norm_num only [zero_div] at hn hd
    linarith

set_option maxHeartbeats 2000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
theorem easy_probabilities :
    (55895055/10^8:ℝ) ≤ probability (25/4) (1/10) (-99/500) (101/500) 0 ∧
    probability (25/4) (1/10) (-101/500) (99/500) 0 ≤ 57058537/10^8 := by
  unfold probability
  constructor
  · apply (le_div_iff₀ (scale_pos _ _ (by norm_num))).mpr
    have hn := easy_lower_num.1
    have hd := easy_lower_den.2
    norm_num only [zero_div] at hn hd
    linarith
  · apply (div_le_iff₀ (scale_pos _ _ (by norm_num))).mpr
    have hn := easy_upper_num.2
    have hd := easy_upper_den.1
    norm_num only [zero_div] at hn hd
    linarith

set_option maxHeartbeats 2000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- A common outward total-failure bound covers both printed tails. -/
theorem control_failure {ε₀ : ℝ} (hε : ε₀ ≤ 1/10000) :
    ε₀+blockBill 1 (1/50) (1/5) (101/500) 300 (202/111) ≤ 100007/10^9 ∧
    ε₀+blockBill 1 (1/10) (1/5) (101/500) 300 (202/151) ≤ 100007/10^9 := by
  have hh := hard_control_tail
  have he := easy_control_tail
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Rational propagation of the full completion denominator. -/
theorem control_intervals {εh εe Ah Ae Qh Qe : ℝ}
    (heh : εh ≤ 100007/10^9) (hee : εe ≤ 100007/10^9)
    (hAh : max 0 (probability (25/4) (1/50) (-99/500) (101/500) 0-εh) ≤ Ah)
    (hAe : max 0 (probability (25/4) (1/10) (-99/500) (101/500) 0-εe) ≤ Ae)
    (hBh : Ah ≤ min 1 ((probability (25/4) (1/50) (-101/500) (99/500) 0+εh)/(1-εh)))
    (hBe : Ae ≤ min 1 ((probability (25/4) (1/10) (-101/500) (99/500) 0+εe)/(1-εe)))
    (hQh : |Qh-3/4| ≤ (7/2000+εh/2)/(1-εh))
    (hQe : |Qe-3/4| ≤ (7/2000+εe/2)/(1-εe)) :
    Qh-Ah ∈ Icc (22738/10^5:ℝ) (24652/10^5) ∧
    Qe-Ae ∈ Icc (17570/10^5:ℝ) (19471/10^5) ∧
    (3268/10^5:ℝ) < (Qh-Ah)-(Qe-Ae) := by
  have dh : (0:ℝ)<1-εh := by linarith
  have de : (0:ℝ)<1-εe := by linarith
  have ah := (le_max_right _ _).trans hAh
  have ae := (le_max_right _ _).trans hAe
  have bh := (le_div_iff₀ dh).mp (hBh.trans (min_le_right _ _))
  have be := (le_div_iff₀ de).mp (hBe.trans (min_le_right _ _))
  have qh := (le_div_iff₀ dh).mp hQh
  have qe := (le_div_iff₀ de).mp hQe
  have qh' : |Qh-3/4| ≤ (3551/10^6:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left heh (abs_nonneg (Qh-3/4))]
  have qe' : |Qe-3/4| ≤ (3551/10^6:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hee (abs_nonneg (Qe-3/4))]
  have ah' : (50703723/10^8:ℝ) ≤ Ah := by linarith [hard_probabilities.1]
  have ae' : (55885054/10^8:ℝ) ≤ Ae := by linarith [easy_probabilities.1]
  have bh' : Ah ≤ (51906345/10^8:ℝ) := by
    have hb0 : 0 ≤ Ah := (le_max_left _ _).trans hAh
    nlinarith [hard_probabilities.2,mul_le_mul_of_nonneg_left heh hb0]
  have be' : Ae ≤ (57074247/10^8:ℝ) := by
    have hb0 : 0 ≤ Ae := (le_max_left _ _).trans hAe
    nlinarith [easy_probabilities.2,mul_le_mul_of_nonneg_left hee hb0]
  have hh := abs_le.mp qh'
  have he := abs_le.mp qe'
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩

end
end MindFormal.ScalarExit
