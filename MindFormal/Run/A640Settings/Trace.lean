import MindFormal.Run.A595Carried.Trace
import MindFormal.Tools.A640Settings.Filters

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Direct kernel change on the short-trace run, plus the entire changed
activity history. No native writer, clock or return is held here. -/
theorem paired_trace (long short : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {t : ℝ} (ht : 0 ≤ t)
    (hstart : mindTrace (long.state 0) i l = mindTrace (short.state 0) i l) :
    mindTrace (long.state t) i l-mindTrace (short.state t) i l =
      (Real.exp (-long.data.rate l*t)*mindTrace (short.state 0) i l+
        long.data.rate l*(∫ s in (0:ℝ)..t,
          Real.exp (-long.data.rate l*(t-s))*mindActivity (short.state s) i)) -
      (Real.exp (-short.data.rate l*t)*mindTrace (short.state 0) i l+
        short.data.rate l*(∫ s in (0:ℝ)..t,
          Real.exp (-short.data.rate l*(t-s))*mindActivity (short.state s) i)) +
      long.data.rate l*(∫ s in (0:ℝ)..t,
        Real.exp (-long.data.rate l*(t-s))*
          (mindActivity (long.state s) i-mindActivity (short.state s) i)) := by
  have hc (G : PhysicalGlobalData N n T Λ) :
      Continuous (fun s : ℝ ↦ Real.exp (-long.data.rate l*(t-s))*mindActivity (G.state s) i) := by
    have he : Continuous (fun s : ℝ ↦ Real.exp (-long.data.rate l*(t-s))) := by fun_prop
    exact he.mul ((continuous_apply _).comp G.state.continuous)
  have he : (∫ s in (0:ℝ)..t, Real.exp (-long.data.rate l*(t-s))*
        (mindActivity (long.state s) i-mindActivity (short.state s) i)) =
      (∫ s in (0:ℝ)..t, Real.exp (-long.data.rate l*(t-s))*mindActivity (long.state s) i)-
      (∫ s in (0:ℝ)..t, Real.exp (-long.data.rate l*(t-s))*mindActivity (short.state s) i) := by
    conv_lhs => enter [1, s]; rw [mul_sub]
    exact intervalIntegral.integral_sub ((hc long).intervalIntegrable _ _)
      ((hc short).intervalIntegrable _ _)
  rw [A595Carried.actual_trace_convolution long i l ht,
    A595Carried.actual_trace_convolution short i l ht, hstart, he]
  ring

theorem paired_trace_feedback_bound (long short : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {t D : ℝ} (ht : 0 ≤ t)
    (hD : ∀ s ∈ Icc 0 t, |mindActivity (long.state s) i-mindActivity (short.state s) i| ≤ D) :
    |long.data.rate l*(∫ s in (0:ℝ)..t, Real.exp (-long.data.rate l*(t-s))*
      (mindActivity (long.state s) i-mindActivity (short.state s) i))| ≤
      (1-Real.exp (-long.data.rate l*t))*D :=
  filtered_difference_bound (long.rate_nonneg l) ht _
    (((continuous_apply _).comp long.state.continuous).sub
      ((continuous_apply _).comp short.state.continuous)) hD

end
end MindFormal.A640Settings
