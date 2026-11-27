import MindFormal.Tools.A595Carried.ConvolutionDifference
import MindFormal.Tools.A595Carried.TraceSettling
import MindFormal.Tools.A617Judgment.SupportEnvelopeIntegrals

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open A595Carried A617Judgment.SupportLearning

/-- Absolute deviations pass through the positive exponential kernel,
including the entering deviation. -/
theorem filter_abs {ν t x:ℝ} (hν:0 < ν) (ht:0≤t) (f:ℝ→ℝ):
    |expConv ν x f t|≤expConv ν |x| (fun s ↦ |f s|) t:=by
  rw [expConv_eq,expConv_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_mul,abs_of_pos hν]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hν.le
  have hh:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=fun s ↦
    Real.exp (-ν*(t-s))*f s) ht
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using hh

theorem filter_held_error {ν a d t:ℝ} (hν:0<ν) (ha:0≤a) (hd:0≤d) (ht:0≤t)
    (f:ℝ→ℝ) (hf:IntervalIntegrable f volume 0 t)
    (hb:∀ s∈Icc 0 t,|f s-a|≤d):
    |expConv ν 0 f t-a|≤a*Real.exp (-ν*t)+d:=by
  have he:expConv ν 0 f t-a=expConv ν (-a) (fun s ↦ f s-a) t:=by
    calc
      _ = expConv ν 0 f t-expConv ν a (fun _ ↦ a) t:=by rw [expConv_constant hν]
      _ = _:=by simpa only [zero_sub] using
          (expConv_difference (ν:=ν) (x:=0) (y:=a) f (fun _ ↦ a) hf intervalIntegrable_const)
  rw [he]
  have hh:=filter_abs (x:=-a) hν ht (fun s ↦ f s-a)
  rw [abs_neg,abs_of_nonneg ha] at hh
  have hm:=expConv_mono hν ht (le_rfl : a≤a)
    (hf.sub intervalIntegrable_const).abs intervalIntegrable_const hb
  apply (hh.trans hm).trans
  rw [CT1.filtered_constant hν]
  nlinarith [mul_nonneg hd (Real.exp_pos (-ν*t)).le]

/-- A fast first filter's target error costs one entering exponential;
passing that error through D4 costs a second entering exponential. -/
theorem two_filter_errors {ν a d t:ℝ} (hν:0 < ν) (ha:0≤a) (hd:0≤d) (ht:0≤t)
    (x:ℝ→ℝ) (hx:Continuous x)
    (hb:∀ s∈Icc 0 t,|x s-a|≤a*Real.exp (-ν*s)+d):
    |expConv ν 0 x t-a|≤a*(1+ν*t)*Real.exp (-ν*t)+d:=by
  have he:expConv ν 0 x t-a=expConv ν (-a) (fun s ↦ x s-a) t:=by
    calc
      _ = expConv ν 0 x t-expConv ν a (fun _ ↦ a) t:=by rw [expConv_constant hν]
      _ = _:=by
        simpa only [zero_sub] using (expConv_difference (ν:=ν) (x:=0) (y:=a)
          x (fun _ ↦ a) (hx.intervalIntegrable _ _) intervalIntegrable_const)
  rw [he]
  have habs:Continuous (fun s ↦ |x s-a|):= (hx.sub continuous_const).abs
  have hf:=filter_abs (x:=-a) hν ht (fun s ↦ x s-a)
  have htarg:=trace_envelope (lr:=ν) (γ:=ν) (c:=ν) (X:=a) (e:=d) (r0:=a)
    hν ht le_rfl le_rfl ha hd le_rfl (fun s ↦ |x s-a|) habs hb
  rw [abs_neg,abs_of_nonneg ha] at hf
  exact hf.trans htarg

/-- The two entering ramps have integrated bills a/ν and 2a/ν. -/
theorem fast_ramp_integrals {ν a d T:ℝ} (hν:0 < ν) (ha:0≤a) (hT:0≤T):
    (∫ t in 0..T,a*Real.exp (-ν*t)+d)≤a/ν+d*T ∧
    (∫ t in 0..T,a*(1+ν*t)*Real.exp (-ν*t)+d)≤2*a/ν+d*T:=by
  constructor
  · exact blankX_integral_le ha hν hT
  · have hi:Continuous (fun t:ℝ ↦ a*(1+ν*t)*Real.exp (-ν*t)):=by fun_prop
    rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    have hh:=polynomial_decay_integral_le hν hT ha (mul_nonneg ha hν.le) (le_rfl : (0:ℝ)≤0)
    simp only [zero_mul,mul_zero,add_zero,zero_div] at hh
    have he:(fun t:ℝ ↦ a*(1+ν*t)*Real.exp (-ν*t))=
        fun t ↦ (a+(a*ν)*t)*Real.exp (-ν*t):=by funext t;ring
    rw [he]
    have heq:a/ν+a*ν/ν^2=2*a/ν:=by field_simp;ring
    rw [heq] at hh
    linarith

end
end MindFormal.A640SharedReports
