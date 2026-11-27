import MindFormal.Tools.A595Carried.PracticeAlgebra

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.OmissionLeading
noncomputable section
open Set MeasureTheory

def carriedPresence (x r t : ℝ) : ℝ := (r+x*t)*Real.exp (-t)

theorem conv_decay (x r t : ℝ) :
    expConv 1 r (fun s ↦ x*Real.exp (-s)) t=carriedPresence x r t := by
  have he : (fun s : ℝ ↦ Real.exp s*(x*Real.exp (-s)))=fun _ ↦ x := by
    funext s
    have h : Real.exp s*Real.exp (-s)=1 := by rw [← Real.exp_add]; simp
    linear_combination x*h
  simp only [expConv,one_mul,neg_one_mul,he,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,carriedPresence]
  ring

theorem carriedPresence_bounds {x r t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    carriedPresence x r t ∈ Icc (0 : ℝ) 2 := by
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hp := Real.exp_pos (-t)
  have hm : 0 ≤ r+x*t ∧ r+x*t ≤ 2 := by
    constructor
    · exact add_nonneg hr.1 (mul_nonneg hx.1 ht.1)
    · nlinarith [hx.1,hx.2,hr.2,ht.1,ht.2]
  unfold carriedPresence
  exact ⟨mul_nonneg hm.1 hp.le,(mul_le_mul_of_nonneg_left he hm.1).trans (by linarith)⟩

def opponentGap : ℝ := (Z1 1/4)/8*(∫ s in (0 : ℝ)..1,Real.exp (-s)*Z0 s)

theorem opponentGap_pos : 0 < opponentGap := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-s)*Z0 s) := by unfold Z0; fun_prop
  have hi : 0 < ∫ s in (0 : ℝ)..1,Real.exp (-s)*Z0 s := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hc.continuousOn
    · intro s hs
      exact (mul_pos (Real.exp_pos _) ((filters_positive hs.1).1.trans
        (filters_positive hs.1).2.1)).le
    · exact ⟨1,by norm_num,mul_pos (Real.exp_pos _)
        ((filters_positive (by norm_num : (0 : ℝ) < 1)).1.trans
          (filters_positive (by norm_num : (0 : ℝ) < 1)).2.1)⟩
  exact mul_pos (div_pos (div_pos (filters_positive (by norm_num : (0 : ℝ) < 1)).1
    (by norm_num)) (by norm_num)) hi

/-- A uniform strictly negative integral for every third-content entering
activity and trace produced by the positive priming block. -/
theorem opponent_integral {x r : ℝ} (hx : 0 ≤ x) (hr : Z1 1 / 4 ≤ r) :
    (∫ s in (0 : ℝ)..1,carriedPresence x r s*(Z1 s/8-Z0 s/4)) ≤ -opponentGap := by
  have hc : Continuous (fun s : ℝ ↦ carriedPresence x r s*(Z1 s/8-Z0 s/4)) := by
    unfold carriedPresence Z1 Z0
    fun_prop
  have hc' : Continuous (fun s : ℝ ↦ -(Z1 1/4)/8*(Real.exp (-s)*Z0 s)) := by
    unfold Z0
    fun_prop
  have hh := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1) (hc.intervalIntegrable 0 1) (hc'.intervalIntegrable 0 1) (by
      intro s hs
      have hz := omission_filter_bounds hs.1
      have h01 : Z1 s ≤ Z0 s := by
        by_cases h : s=0
        · subst s; simp [Z0,Z1]
        · exact (filters_positive (lt_of_le_of_ne hs.1 (Ne.symm h))).2.1.le
      have hr0 : 0 ≤ r := (div_nonneg (omission_filter_bounds (by norm_num : (0 : ℝ) ≤ 1)).2.1
        (by norm_num)).trans hr
      have hC : 0 ≤ carriedPresence x r s :=
        mul_nonneg (add_nonneg hr0 (mul_nonneg hx hs.1)) (Real.exp_pos _).le
      have hl : (Z1 1/4)*Real.exp (-s) ≤ carriedPresence x r s := by
        unfold carriedPresence
        exact mul_le_mul_of_nonneg_right (by nlinarith [hs.1]) (Real.exp_pos _).le
      have hrate : Z1 s/8-Z0 s/4 ≤ -Z0 s/8 := by linarith
      calc
        carriedPresence x r s*(Z1 s/8-Z0 s/4) ≤ carriedPresence x r s*(-Z0 s/8) :=
          mul_le_mul_of_nonneg_left hrate hC
        _ ≤ ((Z1 1/4)*Real.exp (-s))*(-Z0 s/8) :=
          mul_le_mul_of_nonpos_right hl (by linarith [hz.1.1])
        _ = -(Z1 1/4)/8*(Real.exp (-s)*Z0 s) := by ring)
  rw [intervalIntegral.integral_const_mul] at hh
  simpa only [opponentGap,neg_div,neg_mul] using hh

end
end MindFormal.A595Carried.OmissionLeading
