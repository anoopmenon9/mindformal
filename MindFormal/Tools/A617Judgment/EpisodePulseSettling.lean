import MindFormal.Tools.A617Judgment.EpisodePulseCoefficients
import MindFormal.Tools.A617Judgment.EpisodeCalibrationScale
set_option linter.style.header false

namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MindFormal.LikelihoodCalculus

theorem pulse_lag_bound {z : ℝ} (hz : 0 ≤ z) :
    oldPulse z+(1-newPulse z) ≤ 4*Real.exp (-z/2) := by
  have hp : 0 ≤ (1+2*z)*Real.exp (-(2*z)) := by positivity
  have hlead : oldPulse z+(1-newPulse z) ≤ 2*(1+z)*Real.exp (-z) := by
    dsimp [oldPulse,newPulse]
    linarith
  have ht : 1+z ≤ 2*Real.exp (z/2) := by linarith [Real.add_one_le_exp (z/2)]
  have hm := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-z)).le
  have he : Real.exp (z/2)*Real.exp (-z)=Real.exp (-z/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc,he] at hm
  linarith

theorem finite_pulse_settling_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ ν : ℝ, 0 < ν → ν⁻¹ < r →
      oldPulse (ν/2)+(1-newPulse (ν/2)) < ε := by
  obtain ⟨r,hr,hsettle⟩ := finite_settling_radius (show 0 < ε/4 by positivity)
  refine ⟨r/2,by positivity,?_⟩
  intro ν hν hv
  have hinv : (ν/2)⁻¹ < r := by
    rw [inv_div]
    change 2*ν⁻¹ < r
    linarith
  have he := hsettle (ν/2) (by positivity) hinv
  have hb := pulse_lag_bound (show 0 ≤ ν/2 by positivity)
  linarith

theorem pulse_last_error {z p q : ℝ} (hz : 0 ≤ z)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |p*oldPulse z+q*newPulse z-q| ≤ oldPulse z+(1-newPulse z) := by
  obtain ⟨ho,_⟩ := pulse_weights_nonneg (ν := z) (H := 1) hz (by norm_num)
  simp only [mul_one] at ho
  have hn : 0 ≤ 1-newPulse z := by
    dsimp [newPulse]
    have hh : 0 ≤ (1+z)*Real.exp (-z) := by positivity
    linarith
  have he : p*oldPulse z+q*newPulse z-q=p*oldPulse z-q*(1-newPulse z) := by ring
  rw [he]
  have ht := abs_sub_le (p*oldPulse z) 0 (q*(1-newPulse z))
  simp only [sub_zero,zero_sub,abs_neg,
    abs_of_nonneg (mul_nonneg hp0 ho),abs_of_nonneg (mul_nonneg hq0 hn)] at ht
  exact ht.trans (add_le_add (mul_le_of_le_one_left ho hp1) (mul_le_of_le_one_left hn hq1))

end
end MindFormal.A617Judgment.Episodes
