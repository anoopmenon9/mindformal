import Mathlib
import MindFormal.Tools.FiniteMargins
set_option linter.style.header false

namespace MindFormal.LikelihoodCalculus
noncomputable section
open Set

def newPulse (z : ℝ) : ℝ := 1 - (1 + z) * Real.exp (-z)
def oldPulse (z : ℝ) : ℝ :=
  (1 + z) * Real.exp (-z) - (1 + 2 * z) * Real.exp (-(2 * z))
def orderCoefficient (z : ℝ) : ℝ :=
  (1 - Real.exp (-z)) * (1 - (1 + 2 * z) * Real.exp (-z))

theorem pulse_step_convolution (ν H : ℝ) :
    (∫ t in (0 : ℝ)..H, ν * Real.exp (-ν * (H - t)) * (1 - Real.exp (-ν * t))) =
      newPulse (ν * H) := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-ν * (H - t)) - ν * t * Real.exp (-ν * H)
  have hd (t : ℝ) : HasDerivAt F
      (ν * Real.exp (-ν * (H - t)) * (1 - Real.exp (-ν * t))) t := by
    have he : Real.exp (-ν * (H - t)) * Real.exp (-ν * t) = Real.exp (-ν * H) := by
      rw [← Real.exp_add]
      congr 1
      ring
    convert ((((hasDerivAt_const t H).sub (hasDerivAt_id t)).const_mul (-ν)).exp).sub
      (((hasDerivAt_id t).const_mul ν).mul_const (Real.exp (-ν * H))) using 1
    · rfl
    · simp only [zero_sub, mul_neg, neg_neg, mul_one]
      change ν * Real.exp (-ν * (H - t)) * (1 - Real.exp (-ν * t)) =
        Real.exp (-ν * (H - t)) * ν - ν * Real.exp (-ν * H)
      linear_combination -ν * he
  have hi : IntervalIntegrable
      (fun t ↦ ν * Real.exp (-ν * (H - t)) * (1 - Real.exp (-ν * t)))
      MeasureTheory.volume 0 H := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi]
  simp [F, newPulse]
  ring

theorem pulse_controls (z : ℝ) :
    newPulse 0 = 0 ∧ oldPulse 0 = 0 ∧ oldPulse z = newPulse (2 * z) - newPulse z := by
  refine ⟨by simp [newPulse], by simp [oldPulse], ?_⟩
  unfold newPulse oldPulse
  ring

theorem pulse_factorization (z : ℝ) :
    newPulse z - oldPulse z = orderCoefficient z ∧
      newPulse z + oldPulse z = 1 - (1 + 2 * z) * Real.exp (-(2 * z)) := by
  have he : Real.exp (-(2 * z)) = Real.exp (-z) * Real.exp (-z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor <;> dsimp [newPulse, oldPulse, orderCoefficient] <;> rw [he] <;> ring

/-- Strict convexity compares the two secants through zero and a positive root. -/
theorem exp_root_signs {r : ℝ} (hr : 0 < r) (he : Real.exp r = 1 + 2 * r) :
    (∀ z, 0 < z → z < r → Real.exp z < 1 + 2 * z) ∧
      (∀ z, r < z → 1 + 2 * z < Real.exp z) := by
  constructor
  · intro z hz hzr
    have h := strictConvexOn_exp.slope_strict_mono_adjacent
      (mem_univ (0 : ℝ)) (mem_univ r) hz hzr
    simp only [Real.exp_zero, sub_zero, he] at h
    rw [div_lt_div_iff₀ hz (sub_pos.mpr hzr)] at h
    nlinarith
  · intro z hrz
    have h := strictConvexOn_exp.slope_strict_mono_adjacent
      (mem_univ (0 : ℝ)) (mem_univ z) hr hrz
    simp only [Real.exp_zero, sub_zero, he] at h
    rw [div_lt_div_iff₀ hr (sub_pos.mpr hrz)] at h
    nlinarith

theorem positive_exp_root : ∃! r : ℝ, 0 < r ∧ Real.exp r = 1 + 2 * r := by
  let f : ℝ → ℝ := fun z ↦ Real.exp z - (1 + 2 * z)
  have hc : Continuous f := by fun_prop
  have h1 : f 1 < 0 := by dsimp [f]; linarith [Real.exp_one_lt_d9]
  have he4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul (1 : ℝ) 4
  have h4 : 0 < f 4 := by
    dsimp [f]
    rw [he4]
    have h := Real.exp_one_gt_two
    nlinarith [sq_nonneg ((Real.exp 1) ^ 2 - 4)]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4)
    hc.continuousOn ⟨h1.le, h4.le⟩
  have hrp : 0 < r := by linarith [hr.1]
  have her : Real.exp r = 1 + 2 * r := sub_eq_zero.mp he
  refine ⟨r, ⟨hrp, her⟩, ?_⟩
  rintro z ⟨hz, hez⟩
  rcases lt_trichotomy z r with h | h | h
  · have := (exp_root_signs hrp her).1 z hz h
    linarith
  · exact h
  · have := (exp_root_signs hrp her).2 z h
    linarith

theorem pulse_signs {r : ℝ} (hr : 0 < r) (he : Real.exp r = 1 + 2 * r) :
    orderCoefficient 0 = 0 ∧ orderCoefficient r = 0 ∧
      (∀ z, 0 < z → z < r → orderCoefficient z < 0) ∧
      (∀ z, r < z → 0 < orderCoefficient z) ∧
      (∀ z, 0 ≤ z → newPulse z + oldPulse z < 1) := by
  have hsecond (z : ℝ) :
      1 - (1 + 2 * z) * Real.exp (-z) =
        (Real.exp z - (1 + 2 * z)) / Real.exp z := by
    rw [Real.exp_neg]
    field_simp
  refine ⟨by simp [orderCoefficient], ?_, ?_, ?_, ?_⟩
  · dsimp [orderCoefficient]
    rw [hsecond, he]
    simp
  · intro z hz hzr
    apply mul_neg_of_pos_of_neg
    · have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
      linarith
    · rw [hsecond]
      exact div_neg_of_neg_of_pos (sub_neg.mpr ((exp_root_signs hr he).1 z hz hzr))
        (Real.exp_pos z)
  · intro z hrz
    apply mul_pos
    · have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hr.trans hrz))
      linarith
    · rw [hsecond]
      exact div_pos (sub_pos.mpr ((exp_root_signs hr he).2 z hrz)) (Real.exp_pos z)
  · intro z hz
    rw [(pulse_factorization z).2]
    have := mul_pos (by linarith : 0 < 1 + 2 * z) (Real.exp_pos (-(2 * z)))
    linarith

/-- The two actual read errors are paid separately, including either zero error. -/
theorem pulse_read_margin (z p q base x12 x21 e12 e21 : ℝ)
    (h12 : |x12 - (base + p * oldPulse z + q * newPulse z)| ≤ e12)
    (h21 : |x21 - (base + q * oldPulse z + p * newPulse z)| ≤ e21) :
    |(x12 - x21) - (q - p) * orderCoefficient z| ≤ e12 + e21 ∧
      (e12 + e21 < |(q - p) * orderCoefficient z| →
        ((0 < x12 - x21) ↔ 0 < (q - p) * orderCoefficient z) ∧
        ((x12 - x21 < 0) ↔ (q - p) * orderCoefficient z < 0)) := by
  have he : (base + p * oldPulse z + q * newPulse z) -
      (base + q * oldPulse z + p * newPulse z) = (q - p) * orderCoefficient z := by
    rw [← (pulse_factorization z).1]
    ring
  have hb : |(x12 - x21) - (q - p) * orderCoefficient z| ≤ e12 + e21 := by
    rw [← he]
    have h := abs_sub_le (x12 - (base + p * oldPulse z + q * newPulse z)) 0
      (x21 - (base + q * oldPulse z + p * newPulse z))
    simp only [sub_zero, zero_sub, abs_neg] at h
    have hid : (x12 - x21) - ((base + p * oldPulse z + q * newPulse z) -
        (base + q * oldPulse z + p * newPulse z)) =
        (x12 - (base + p * oldPulse z + q * newPulse z)) -
          (x21 - (base + q * oldPulse z + p * newPulse z)) := by ring
    rw [hid]
    exact h.trans (add_le_add h12 h21)
  exact ⟨hb, fun hm ↦ margin_sign hb hm⟩

end
end MindFormal.LikelihoodCalculus
