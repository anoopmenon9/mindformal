import MindFormal.Tools.A595Carried.ConvolutionRestart
import MindFormal.Tools.A595Carried.ConvolutionBarrier

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory

theorem filtered_constant {ρ : ℝ} (hρ : 0 < ρ) (r a t : ℝ) :
    expConv ρ r (fun _ ↦ a) t=a+(r-a)*Real.exp (-ρ*t) := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  have he := expKernel_integral hρ t
  linear_combination a*he

/-- The plateau keeps its actual entering trace. All activity before the
switch is retained by the restart identity. -/
theorem filtered_plateau {ρ r a b t : ℝ} (hρ : 0 < ρ) (hbt : b ≤ t)
    (x : ℝ → ℝ) (hx : Continuous x) (heq : ∀ s ∈ Icc b t,x s=a) :
    expConv ρ r x t=a+(expConv ρ r x b-a)*Real.exp (-ρ*(t-b)) := by
  have hs : b+(t-b)=t := by ring
  have hr := expConv_restart (ν := ρ) (x := r) (a := b) (t := t-b) x
    (hx.intervalIntegrable 0 b) (hx.intervalIntegrable b (b+(t-b)))
  rw [hs] at hr
  rw [hr]
  have hc : expConv ρ (expConv ρ r x b) (fun s ↦ x (b+s)) (t-b)=
      expConv ρ (expConv ρ r x b) (fun _ ↦ a) (t-b) := by
    unfold expConv
    congr 3
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le (sub_nonneg.mpr hbt)] at hs'
    dsimp only
    rw [heq (b+s) ⟨by linarith [hs'.1],by linarith [hs'.2]⟩]
  rw [hc,filtered_constant hρ]

/-- One physical ramp of length one has a finite trace-lag bill,
uniform in the subsequent coholding duration and learning gain. -/
theorem unit_ramp_errors {r a H t : ℝ} (x : ℝ → ℝ) (hx : Continuous x)
    (hr : r ∈ Icc 0 1) (ha : a ∈ Icc 0 1)
    (hbox : ∀ s ∈ Icc 0 H,x s ∈ Icc 0 1)
    (hflat : ∀ s ∈ Icc 1 H,x s=a) (ht : t ∈ Icc 0 H) :
    |x t-a| ≤ Real.exp (1-t) ∧
      |expConv 1 r x t-a| ≤ Real.exp (1-t) := by
  have htrace (s : ℝ) (hs : s ∈ Icc 0 H) : expConv 1 r x s ∈ Icc 0 1 := by
    have h := expConv_bounds (by norm_num : (0 : ℝ) < 1) hs.1 hr.1
      (hx.intervalIntegrable 0 s)
      (fun z hz ↦ (hbox z ⟨hz.1,hz.2.trans hs.2⟩).1)
      (fun z hz ↦ (hbox z ⟨hz.1,hz.2.trans hs.2⟩).2)
    simpa only [mem_Icc,max_eq_right hr.2] using h
  have hdiff {y : ℝ} (hy : y ∈ Icc 0 1) : |y-a| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hy.1,ha.2],by linarith [hy.2,ha.1]⟩
  by_cases ht₁ : t ≤ 1
  · have he : 1 ≤ Real.exp (1-t) := Real.one_le_exp_iff.mpr (by linarith)
    exact ⟨(hdiff (hbox t ht)).trans he,(hdiff (htrace t ht)).trans he⟩
  · have h₁ : (1 : ℝ) ∈ Icc 0 H := ⟨by norm_num,(le_of_not_ge ht₁).trans ht.2⟩
    have htail := filtered_plateau (r := r) (by norm_num : (0 : ℝ) < 1)
      (le_of_not_ge ht₁) x hx (fun s hs ↦ hflat s ⟨hs.1,hs.2.trans ht.2⟩)
    refine ⟨?_,?_⟩
    · rw [hflat t ⟨le_of_not_ge ht₁,ht.2⟩,sub_self,abs_zero]
      exact (Real.exp_pos _).le
    · rw [htail,add_sub_cancel_left,abs_mul,abs_of_pos (Real.exp_pos _)]
      have he : -((1 : ℝ))*(t-1)=1-t := by ring
      rw [he]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hdiff (htrace 1 h₁)) (Real.exp_pos (1-t)).le

theorem ramp_error_integral (H : ℝ) :
    (∫ t in (0 : ℝ)..H,Real.exp (1-t)) ≤ Real.exp 1 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ -Real.exp (1-t)) (Real.exp (1-t)) t := by
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp).neg using 1
    · rfl
    · simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (1-t)).intervalIntegrable 0 H)
  simp only [sub_zero] at hi
  linarith [Real.exp_pos (1-H)]

end
end MindFormal.A595Carried.CT1
