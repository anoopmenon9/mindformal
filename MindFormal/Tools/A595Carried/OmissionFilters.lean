import MindFormal.Tools.A595Carried.ConvolutionRestart
import MindFormal.Tools.A595Carried.OmissionLeading

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.OmissionLeading
noncomputable section
open Set MeasureTheory

theorem conv_const (x q t : ℝ) :
    expConv 1 x (fun _ ↦ q) t=Real.exp (-t)*x+q*Z0 t := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  have h := expKernel_integral (by norm_num : (0:ℝ)<1) t
  simp only [one_mul,neg_one_mul] at h ⊢
  rw [h]
  simp only [Z0,mul_comm q]

theorem conv_Z0 (q t : ℝ) : expConv 1 0 (fun s ↦ q*Z0 s) t=q*Z1 t := by
  have hd (s : ℝ) : HasDerivAt (fun z : ℝ ↦ Real.exp z-z) (Real.exp s-1) s :=
    (Real.hasDerivAt_exp s).sub (hasDerivAt_id s)
  have he : (fun s : ℝ ↦ Real.exp s*(q*Z0 s))=(fun s ↦ q*(Real.exp s-1)) := by
    funext s
    have hh : Real.exp s*Real.exp (-s)=1 := by rw [← Real.exp_add]; simp
    dsimp only [Z0]
    linear_combination -q*hh
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp s-1)).intervalIntegrable 0 t)
  simp only [expConv,one_mul,neg_one_mul,zero_add,he,
    intervalIntegral.integral_const_mul,hi,Real.exp_zero,sub_zero,Z1]
  have hh : Real.exp (-t)*Real.exp t=1 := by rw [← Real.exp_add]; simp
  linear_combination q*hh

theorem conv_uniform_error {x xb d e t : ℝ} {T Tb : ℝ → ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ e)
    (hT : IntervalIntegrable T volume 0 t) (hTb : IntervalIntegrable Tb volume 0 t)
    (hx : |x - xb| ≤ d) (h : ∀ s ∈ Icc 0 t, |T s - Tb s| ≤ e) :
    |expConv 1 x T t-expConv 1 xb Tb t| ≤ d+e := by
  have hh := expConv_sub_le (by norm_num : (0:ℝ)<1) ht hT hTb hx
  have hm : (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*|T s-Tb s|) ≤
      ∫ s in (0:ℝ)..t,Real.exp (-(t-s))*e := by
    apply intervalIntegral.integral_mono_on ht
    · exact (hT.sub hTb).abs.continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-(t-s))*e)).intervalIntegrable 0 t
    · intro s hs
      exact mul_le_mul_of_nonneg_left (h s hs) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const] at hm
  have hk := expKernel_integral (by norm_num : (0:ℝ)<1) t
  simp only [one_mul,neg_one_mul] at hk hh
  rw [hk] at hm
  have hn := mul_nonneg he (Real.exp_pos (-t)).le
  nlinarith

theorem integral_Z1_pos : 0 < ∫ s in (0:ℝ)..1,Z1 s/4 := by
  have hc : Continuous (fun s : ℝ ↦ Z1 s/4) := by unfold Z1; fun_prop
  apply intervalIntegral.integral_pos (by norm_num : (0:ℝ)<1) hc.continuousOn
  · intro s hs
    exact (div_pos (filters_positive hs.1).1 (by norm_num)).le
  · exact ⟨1,by norm_num,(div_pos (filters_positive (by norm_num : (0:ℝ)<1)).1
      (by norm_num))⟩

end
end MindFormal.A595Carried.OmissionLeading
