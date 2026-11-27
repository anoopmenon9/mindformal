import MindFormal.Tools.StepConvolution
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

theorem expConv_sub_exact {ν x y t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    expConv ν x f t-expConv ν y g t=expConv ν (x-y) (fun u ↦ f u-g u) t := by
  have hi := hf.continuousOn_mul (show ContinuousOn (fun u ↦ Real.exp (ν*u)) (uIcc 0 t) by fun_prop)
  have hj := hg.continuousOn_mul (show ContinuousOn (fun u ↦ Real.exp (ν*u)) (uIcc 0 t) by fun_prop)
  simp only [expConv,mul_sub]
  rw [intervalIntegral.integral_sub hi hj]
  ring

theorem expConv_add_exact {ν x y t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    expConv ν (x+y) (fun u ↦ f u+g u) t=expConv ν x f t+expConv ν y g t := by
  have hi := hf.continuousOn_mul (show ContinuousOn (fun u ↦ Real.exp (ν*u)) (uIcc 0 t) by fun_prop)
  have hj := hg.continuousOn_mul (show ContinuousOn (fun u ↦ Real.exp (ν*u)) (uIcc 0 t) by fun_prop)
  simp only [expConv,mul_add]
  rw [intervalIntegral.integral_add hi hj]
  ring

theorem expConv_constant {ν c t : ℝ} (hν : 0 < ν) :
    expConv ν c (fun _ ↦ c) t=c := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  rw [← mul_assoc,expKernel_integral hν t]
  ring

/-- A lead in the actual targets after a cut survives convolution with its exact
finite settling remainder. Earlier targets and the initial difference may be as
unfavorable as minus one. Neither target is replaced by a constant corridor. -/
theorem expConv_lead_after {ν x y a t c : ℝ} {f g : ℝ → ℝ}
    (hν : 0 < ν) (ha : 0 ≤ a) (hat : a < t) (hxy : -1 ≤ x - y)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hprior : ∀ u ∈ Icc 0 t, -1 ≤ f u - g u)
    (hlead : ∀ u ∈ Icc a t, c ≤ f u - g u) :
    c-(1+c)*Real.exp (-ν*(t-a)) ≤ expConv ν x f t-expConv ν y g t := by
  let m : ℝ → ℝ := fun u ↦ -1+Page.stepJump a (1+c) u
  have hm : IntervalIntegrable m volume 0 t :=
    intervalIntegrable_const.add (Page.stepJump_integrable a (1+c) 0 t)
  have hcomp := expConv_mono hν (ha.trans hat.le) hxy hm (hf.sub hg) (by
    intro u hu
    dsimp [m,Page.stepJump]
    split_ifs with hau
    · linarith [hlead u ⟨hau.le,hu.2⟩]
    · simpa only [add_zero] using hprior u hu)
  rw [← expConv_sub_exact hf hg] at hcomp
  have he : expConv ν (-1) m t=c-(1+c)*Real.exp (-ν*(t-a)) := by
    have headd := expConv_add_exact (ν:=ν) (x:=(-1)) (y:=0)
      (f:=fun _ ↦ (-1)) intervalIntegrable_const (Page.stepJump_integrable a (1+c) 0 t)
    simp only [add_zero] at headd
    change expConv ν (-1) (fun u ↦ (-1)+Page.stepJump a (1+c) u) t=_
    rw [headd,
      expConv_constant hν,Page.expConv_stepJump hν ha (ha.trans hat.le),ite_eq_left hat]
    ring
  rwa [he] at hcomp

end
end MindFormal.RetellingSeparation
