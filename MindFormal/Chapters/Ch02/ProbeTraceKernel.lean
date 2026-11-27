import MindFormal.Chapters.Ch02.ListLearningBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology

/-- The raw two-filter step response, with its equal-rate limit. -/
def probeStepRaw (ν lam t : ℝ) : ℝ :=
  if ν=lam then 1-(1+ν*t)*Real.exp (-ν*t)
  else 1-(ν*Real.exp (-lam*t)-lam*Real.exp (-ν*t))/(ν-lam)

/-- The causal step and finite-duration response in (17.3). -/
def probeStep (ν lam t : ℝ) : ℝ := if t ≤ 0 then 0 else probeStepRaw ν lam t
def probeKernel (ν lam t d : ℝ) : ℝ := probeStep ν lam t-probeStep ν lam (t-d)

theorem probeStepRaw_zero (ν lam : ℝ) : probeStepRaw ν lam 0=0 := by
  by_cases he : ν=lam
  · simp [probeStepRaw,he]
  · simp [probeStepRaw,he,sub_ne_zero.mpr he]

theorem probeStepRaw_continuous (ν lam : ℝ) : Continuous (probeStepRaw ν lam) := by
  unfold probeStepRaw
  split_ifs <;> fun_prop

/-- Both versions of the closed form solve the same D4 equation after
the activity step has passed through I. -/
theorem probeStepRaw_solves (ν lam t : ℝ) :
    HasDerivAt (probeStepRaw ν lam)
      (lam*((1-Real.exp (-ν*t))-probeStepRaw ν lam t)) t := by
  by_cases he : ν=lam
  · subst lam
    have hf : probeStepRaw ν ν=(fun s ↦ 1-(1+ν*s)*Real.exp (-ν*s)) := by
      funext s; simp [probeStepRaw]
    rw [hf]
    have hd := ((((hasDerivAt_id t).const_mul ν).const_add 1).mul
      (((hasDerivAt_id t).const_mul (-ν)).exp)).const_sub 1
    convert hd using 1 <;> dsimp only [id_eq,Pi.mul_apply] ; ring
  · have hf : probeStepRaw ν lam=(fun s ↦
        1-(ν*Real.exp (-lam*s)-lam*Real.exp (-ν*s))/(ν-lam)) := by
      funext s; simp [probeStepRaw,he]
    rw [hf]
    have hd := ((((((hasDerivAt_id t).const_mul (-lam)).exp).const_mul ν).sub
      ((((hasDerivAt_id t).const_mul (-ν)).exp).const_mul lam)).div_const (ν-lam)).const_sub 1
    convert hd using 1 <;> dsimp only [id_eq,Pi.sub_apply] ;
      field_simp [sub_ne_zero.mpr he] ; ring

theorem probeStepRaw_eq_expConv {ν lam t : ℝ} (ht : 0 ≤ t) :
    probeStepRaw ν lam t=expConv lam 0 (fun s ↦ 1-Real.exp (-ν*s)) t := by
  have hc := probeStepRaw_continuous ν lam
  have hi : IntervalIntegrable (fun s ↦ lam*((1-Real.exp (-ν*s))-probeStepRaw ν lam s))
      volume 0 t := (by fun_prop : Continuous _).intervalIntegrable _ _
  have heq : ∀ s ∈ Icc 0 t, probeStepRaw ν lam s=probeStepRaw ν lam 0+
      ∫ u in (0 : ℝ)..s, lam*((1-Real.exp (-ν*u))-probeStepRaw ν lam u) := by
    intro s hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ probeStepRaw_solves ν lam u) (hi.mono_set (by
        rw [uIcc_of_le hs.1,uIcc_of_le ht]
        exact Icc_subset_Icc le_rfl hs.2))]
    ring
  have hr := trace_retention ht (fun s ↦ 1-Real.exp (-ν*s)) (probeStepRaw ν lam)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) hc.continuousOn heq
  rw [probeStepRaw_zero] at hr
  simpa only [expConv_eq,zero_mul,mul_zero,zero_add] using hr

theorem probeStep_continuous (ν lam : ℝ) : Continuous (probeStep ν lam) := by
  apply Continuous.if_le continuous_const (probeStepRaw_continuous ν lam)
    continuous_id continuous_const
  intro t ht
  change t=0 at ht
  rw [ht,probeStepRaw_zero]

theorem probeStep_of_nonneg {ν lam t : ℝ} (ht : 0 ≤ t) :
    probeStep ν lam t=probeStepRaw ν lam t := by
  rcases eq_or_lt_of_le ht with he | he
  · simp [← he,probeStep,probeStepRaw_zero]
  · simp [probeStep,not_le.mpr he]

theorem probeStep_of_nonpos {ν lam t : ℝ} (ht : t ≤ 0) : probeStep ν lam t=0 := by
  simp [probeStep,ht]

theorem probeKernel_continuous (ν lam d : ℝ) : Continuous (fun t ↦ probeKernel ν lam t d) :=
  (probeStep_continuous ν lam).sub ((probeStep_continuous ν lam).comp
    (continuous_id.sub continuous_const))

theorem probeStep_hasDerivAt_pos {ν lam t : ℝ} (ht : 0 < t) :
    HasDerivAt (probeStep ν lam)
      (lam*((1-Real.exp (-ν*t))-probeStepRaw ν lam t)) t := by
  apply (probeStepRaw_solves ν lam t).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  simp [probeStep,not_le.mpr (show 0 < s from hs)]

/-- Before the end of the rectangle only its rising step contributes. -/
theorem probeKernel_before_end {ν lam t d : ℝ} (ht : 0 ≤ t) (hd : t ≤ d) :
    probeKernel ν lam t d=probeStepRaw ν lam t := by
  simp [probeKernel,probeStep_of_nonneg ht,probeStep_of_nonpos (sub_nonpos.mpr hd)]

/-- After its end both elementary exponentials contribute. -/
theorem probeKernel_after_end {ν lam t d : ℝ} (hd : 0 ≤ d) (ht : d ≤ t) :
    probeKernel ν lam t d=probeStepRaw ν lam t-probeStepRaw ν lam (t-d) := by
  rw [probeKernel,probeStep_of_nonneg (hd.trans ht),probeStep_of_nonneg (sub_nonneg.mpr ht)]

end
end MindFormal
