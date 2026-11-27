import MindFormal.Chapters.Ch02.ProbeTraceKernel
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology

def probeActivityStep (ν a t : ℝ) : ℝ := if a < t then 1-Real.exp (-ν*(t-a)) else 0

theorem probeActivityStep_continuous (ν a : ℝ) : Continuous (probeActivityStep ν a) := by
  have he : probeActivityStep ν a=(fun t ↦ if t ≤ a then 0 else 1-Real.exp (-ν*(t-a))) := by
    funext t; simp [probeActivityStep,← not_le]
  rw [he]
  apply Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
  intro t ht
  change t=a at ht
  simp [ht]

/-- Translation of the two-filter step response from its actual onset.
Only a change of integration variable is used; no state is restarted. -/
theorem probe_step_trace {ν lam a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    expConv lam 0 (probeActivityStep ν a) t=probeStep ν lam (t-a) := by
  by_cases hat : t ≤ a
  · rw [probeStep_of_nonpos (sub_nonpos.mpr hat),expConv_eq]
    simp only [mul_zero,zero_add]
    have hz : (∫ s in (0 : ℝ)..t, Real.exp (-lam*(t-s))*probeActivityStep ν a s)=0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with s hs
      rw [uIoc_of_le ht] at hs
      simp [probeActivityStep,not_lt.mpr (hs.2.trans hat)]
    rw [hz,mul_zero]
  · have hat' : a < t := not_le.mp hat
    have hc : Continuous (fun s ↦ Real.exp (-lam*(t-s))*probeActivityStep ν a s) :=
      (by fun_prop : Continuous (fun s ↦ Real.exp (-lam*(t-s)))).mul
        (probeActivityStep_continuous ν a)
    have hz : (∫ s in (0 : ℝ)..a, Real.exp (-lam*(t-s))*probeActivityStep ν a s)=0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with s hs
      rw [uIoc_of_le ha] at hs
      simp [probeActivityStep,not_lt.mpr hs.2]
    have hshift : (∫ s in a..t, Real.exp (-lam*(t-s))*probeActivityStep ν a s)=
        ∫ s in (0 : ℝ)..t-a, Real.exp (-lam*((t-a)-s))*(1-Real.exp (-ν*s)) := by
      calc
        _ = ∫ s in a..t, Real.exp (-lam*((t-a)-(s-a)))*(1-Real.exp (-ν*(s-a))) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [] with s hs
          rw [uIoc_of_le hat'.le] at hs
          simp only [probeActivityStep,ite_eq_left hs.1]
          congr 3 ; ring
        _ = _ := by
          change (∫ s in a..t, (fun u ↦ Real.exp (-lam*((t-a)-u))*(1-Real.exp (-ν*u))) (s-a))=_
          simpa only [sub_self] using (intervalIntegral.integral_comp_sub_right
            (fun u ↦ Real.exp (-lam*((t-a)-u))*(1-Real.exp (-ν*u))) (a := a) (b := t) a)
    rw [expConv_eq,probeStep_of_nonneg (sub_nonneg.mpr hat'.le),
      probeStepRaw_eq_expConv (sub_nonneg.mpr hat'.le),expConv_eq]
    simp only [mul_zero,zero_add]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a t),hz,zero_add,hshift]

/-- Two applications of I/D4 give exactly A K(R-l,d), including ν=λ.
This is an identity of the verified comparison, before its error is
transferred to the actual continuing trace. -/
theorem probe_rectangle_trace {ν lam A a d t : ℝ} (hν : 0 < ν)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    expConv lam 0 (expConv ν 0 (studyPulse A a d)) t=A*probeKernel ν lam (t-a) d := by
  have hrect (s : ℝ) (hs : 0 ≤ s) : expConv ν 0 (studyPulse A a d) s=
      A*(probeActivityStep ν a s-probeActivityStep ν (a+d) s) := by
    have he : expConv ν 0 (studyPulse A a d) s=pulseTrace ν (studyPulse A a d) s := by
      rw [expConv_eq]; simp [pulseTrace]
    rw [he,studyPulse_trace hν ha hd hs]
    unfold probeActivityStep
    split_ifs <;> ring
  have hc1 : Continuous (fun s ↦ Real.exp (-lam*(t-s))*probeActivityStep ν a s) :=
    (by fun_prop : Continuous (fun s ↦ Real.exp (-lam*(t-s)))).mul (probeActivityStep_continuous ν a)
  have hc2 : Continuous (fun s ↦ Real.exp (-lam*(t-s))*probeActivityStep ν (a+d) s) :=
    (by fun_prop : Continuous (fun s ↦ Real.exp (-lam*(t-s)))).mul (probeActivityStep_continuous ν (a+d))
  have heq : expConv lam 0 (expConv ν 0 (studyPulse A a d)) t=
      A*(expConv lam 0 (probeActivityStep ν a) t-
        expConv lam 0 (probeActivityStep ν (a+d)) t) := by
    rw [expConv_eq]
    simp only [mul_zero,zero_add]
    have hI : (∫ s in (0 : ℝ)..t, Real.exp (-lam*(t-s))*expConv ν 0 (studyPulse A a d) s)=
        A*(∫ s in (0 : ℝ)..t, Real.exp (-lam*(t-s))*probeActivityStep ν a s-
          Real.exp (-lam*(t-s))*probeActivityStep ν (a+d) s) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [uIcc_of_le ht] at hs
      rw [hrect s hs.1]
      ring
    rw [hI,intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    rw [expConv_eq,expConv_eq]
    simp only [mul_zero,zero_add]
    ring
  rw [heq,probe_step_trace ha ht,probe_step_trace (by linarith : 0 ≤ a+d) ht]
  simp only [probeKernel]
  congr 2
  ring

end
end MindFormal
