import MindFormal.Run.A640Settings.Trace
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- MS6.1, including the feedback remainder and its finite pathwise bound.
This identity even allows additional coefficient differences; in particular
it applies to the printed pair differing only in one trace rate. -/
@[clause "19.69" 2]
theorem result_19_69_2_L646 (long short : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {t : ℝ} (ht : 0 ≤ t)
    (hstart : mindTrace (long.state 0) i l = mindTrace (short.state 0) i l) :
    mindTrace (long.state t) i l-mindTrace (short.state t) i l =
      (Real.exp (-long.data.rate l*t)*mindTrace (short.state 0) i l+
        long.data.rate l*(∫ s in (0:ℝ)..t,
          Real.exp (-long.data.rate l*(t-s))*mindActivity (short.state s) i)) -
      (Real.exp (-short.data.rate l*t)*mindTrace (short.state 0) i l+
        short.data.rate l*(∫ s in (0:ℝ)..t,
          Real.exp (-short.data.rate l*(t-s))*mindActivity (short.state s) i)) +
      long.data.rate l*(∫ s in (0:ℝ)..t, Real.exp (-long.data.rate l*(t-s))*
        (mindActivity (long.state s) i-mindActivity (short.state s) i)) ∧
    ∀ D : ℝ, (∀ s ∈ Icc 0 t,
      |mindActivity (long.state s) i-mindActivity (short.state s) i| ≤ D) →
      |long.data.rate l*(∫ s in (0:ℝ)..t, Real.exp (-long.data.rate l*(t-s))*
        (mindActivity (long.state s) i-mindActivity (short.state s) i))| ≤
          (1-Real.exp (-long.data.rate l*t))*D :=
  ⟨paired_trace long short i l ht hstart, fun _ ↦ paired_trace_feedback_bound long short i l ht⟩

end
end MindFormal.A640Settings
