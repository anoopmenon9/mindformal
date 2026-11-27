import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

theorem increment_bill {a t b : ℝ} (hat : a ≤ t) (w D ξ F : ℝ → ℝ)
    (hD : IntervalIntegrable D volume a t) (hF : IntervalIntegrable F volume a t)
    (hξ : ∀ u ∈ Icc a t, |ξ u| ≤ b)
    (hinc : w t - w a = (∫ z in a..t, D z) + (ξ t - ξ a))
    (hbound : ∀ u ∈ Icc a t, |D u| ≤ F u) :
    |w t-w a| ≤ (∫ u in a..t,F u)+2*b := by
  rw [hinc]
  have hI : |∫ u in a..t,D u| ≤ ∫ u in a..t,F u :=
    (intervalIntegral.abs_integral_le_integral_abs hat).trans
      (intervalIntegral.integral_mono_on hat hD.abs hF hbound)
  have hN : |ξ t-ξ a| ≤ 2*b := (abs_sub _ _).trans (by
    linarith [hξ t ⟨hat,le_rfl⟩,hξ a ⟨le_rfl,hat⟩])
  exact (abs_add_le _ _).trans (add_le_add hI hN)

/-- A signed writer may be compared with a smooth path using the
original accumulated innovation, without differentiating that innovation. -/
theorem noisy_comparison_upper {a t b : ℝ} (hat : a ≤ t)
    (w D ξ v dv : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a t)) (hD : IntervalIntegrable D volume a t)
    (hv : ∀ u, HasDerivAt v (dv u) u)
    (hdv : IntervalIntegrable dv volume a t)
    (hξ : ∀ u ∈ Icc a t, |ξ u| ≤ b)
    (hinc : ∀ u ∈ Icc a t, w t - w u = (∫ z in u..t, D z) + (ξ t - ξ u))
    (hstart : w a ≤ v a)
    (horder : ∀ u ∈ Icc a t, v u ≤ w u → D u ≤ dv u) :
    w t ≤ v t+2*b := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun u ↦ (hv u).continuousAt
  have hh := barrier_upper_le hat (fun u ↦ w u-v u) (fun u ↦ D u-dv u)
    (fun _ ↦ 0) ξ (hw.sub hvc.continuousOn) (hD.sub hdv) intervalIntegrable_const
    (fun _ _ ↦ le_rfl) hξ (by
      intro u hu _
      have hi := hdv.mono_set (by
        rw [uIcc_of_le hu.2,uIcc_of_le hat]
        exact Icc_subset_Icc hu.1 le_rfl)
      have hiD := hD.mono_set (by
        rw [uIcc_of_le hu.2,uIcc_of_le hat]
        exact Icc_subset_Icc hu.1 le_rfl)
      rw [intervalIntegral.integral_sub hiD hi,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hv z) hi]
      linarith [hinc u hu])
    (fun u hu hp ↦ sub_nonpos.mpr (horder u hu (by linarith)))
    (sub_nonpos.mpr hstart)
  simp only [intervalIntegral.integral_zero,zero_add] at hh
  linarith

theorem noisy_comparison_lower {a t b : ℝ} (hat : a ≤ t)
    (w D ξ v dv : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a t)) (hD : IntervalIntegrable D volume a t)
    (hv : ∀ u, HasDerivAt v (dv u) u)
    (hdv : IntervalIntegrable dv volume a t)
    (hξ : ∀ u ∈ Icc a t, |ξ u| ≤ b)
    (hinc : ∀ u ∈ Icc a t, w t - w u = (∫ z in u..t, D z) + (ξ t - ξ u))
    (hstart : v a ≤ w a)
    (horder : ∀ u ∈ Icc a t, w u ≤ v u → dv u ≤ D u) :
    v t-2*b ≤ w t := by
  have hh := noisy_comparison_upper hat (fun u ↦ -w u) (fun u ↦ -D u)
    (fun u ↦ -ξ u) (fun u ↦ -v u) (fun u ↦ -dv u) hw.neg hD.neg
    (fun u ↦ (hv u).neg) hdv.neg (fun u hu ↦ by simpa only [abs_neg] using hξ u hu)
    (fun u hu ↦ by rw [intervalIntegral.integral_neg]; linarith [hinc u hu])
    (neg_le_neg hstart) (fun u hu hp ↦ neg_le_neg (horder u hu (by linarith)))
  linarith

def relaxation (rate level start t : ℝ) : ℝ :=
  level+(start-level)*Real.exp (-rate*t)

theorem relaxation_deriv (rate level start t : ℝ) :
    HasDerivAt (relaxation rate level start)
      (rate*(level-relaxation rate level start t)) t := by
  have h := ((((hasDerivAt_id t).const_mul (-rate)).exp).const_mul (start-level)).const_add level
  convert h using 1
  · ext u
    dsimp only [relaxation,id_eq]
  · dsimp only [relaxation,id_eq]
    ring

theorem relaxation_bounds {rate level start t : ℝ} (hr : 0 ≤ rate)
    (ht : 0 ≤ t) (hs : 0 ≤ start) (hsl : start ≤ level) :
    0 ≤ relaxation rate level start t ∧ relaxation rate level start t ≤ level := by
  have he0 := (Real.exp_pos (-rate*t)).le
  have he1 : Real.exp (-rate*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  dsimp only [relaxation]
  constructor <;> nlinarith

/-- A lower comparison in calendar time uses a lower bound on the
realized gain only where the comparison's full signed forcing is positive. -/
theorem positive_gain_relaxation_lower {a t b rate level start : ℝ} (hat : a ≤ t)
    (w D ξ M F L : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a t)) (hD : IntervalIntegrable D volume a t)
    (hξ : ∀ u ∈ Icc a t, |ξ u| ≤ b)
    (hinc : ∀ u ∈ Icc a t, w t - w u = (∫ z in u..t, D z) + (ξ t - ξ u))
    (hr : 0 ≤ rate) (hs : 0 ≤ start) (hsl : start ≤ level) (hstart : start ≤ w a)
    (heq : ∀ u ∈ Icc a t, D u = M u * (F u - L u * w u))
    (hM : ∀ u ∈ Icc a t, 1 ≤ M u)
    (hL : ∀ u ∈ Icc a t, 0 ≤ L u ∧ L u ≤ rate)
    (hF : ∀ u ∈ Icc a t, rate * level ≤ F u) :
    relaxation rate level start (t-a)-2*b ≤ w t := by
  let v := fun u ↦ relaxation rate level start (u-a)
  apply noisy_comparison_lower hat w D ξ v (fun u ↦ rate*(level-v u)) hw hD
    (fun u ↦ ?_) ((by unfold v relaxation; fun_prop :
      Continuous (fun u : ℝ ↦ rate*(level-v u))).intervalIntegrable _ _) hξ hinc
  · simpa [v,relaxation] using hstart
  · intro u hu hwu
    have hv := relaxation_bounds hr (sub_nonneg.mpr hu.1) hs hsl
    have hl := hL u hu
    have hlw := mul_le_mul_of_nonneg_left hwu hl.1
    have hlv := mul_le_mul_of_nonneg_right hl.2 hv.1
    let A := F u-L u*w u
    have hA : rate*(level-v u) ≤ A := by
      dsimp only [A,v] at *
      nlinarith [hF u hu]
    have hA0 : 0 ≤ A := le_trans (mul_nonneg hr (sub_nonneg.mpr hv.2)) hA
    have hm := mul_le_mul_of_nonneg_right (hM u hu) hA0
    rw [heq u hu]
    change rate*(level-v u) ≤ M u*A
    linarith
  · have hh := (relaxation_deriv rate level start (u-a)).comp u
      ((hasDerivAt_id u).sub_const a)
    simpa only [v,mul_one,Function.comp_def,id_eq] using hh

theorem positive_gain_ceiling {a t b level : ℝ} (hat : a ≤ t)
    (w D ξ M F L : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a t)) (hD : IntervalIntegrable D volume a t)
    (hξ : ∀ u ∈ Icc a t, |ξ u| ≤ b)
    (hinc : ∀ u ∈ Icc a t, w t - w u = (∫ z in u..t, D z) + (ξ t - ξ u))
    (hstart : w a ≤ level)
    (heq : ∀ u ∈ Icc a t, D u = M u * (F u - L u * w u))
    (hM : ∀ u ∈ Icc a t, 0 ≤ M u)
    (hL : ∀ u ∈ Icc a t, 0 ≤ L u)
    (hF : ∀ u ∈ Icc a t, F u ≤ L u * level) :
    w t ≤ level+2*b := by
  apply noisy_comparison_upper hat w D ξ (fun _ ↦ level) (fun _ ↦ 0)
    hw hD (fun u ↦ hasDerivAt_const u _) intervalIntegrable_const hξ hinc hstart
  intro u hu hwu
  have hlw := mul_le_mul_of_nonneg_left hwu (hL u hu)
  have hA : F u-L u*w u ≤ 0 := by linarith [hF u hu]
  rw [heq u hu]
  exact mul_nonpos_of_nonneg_of_nonpos (hM u hu) hA

end
end MindFormal.RetellingSeparation
