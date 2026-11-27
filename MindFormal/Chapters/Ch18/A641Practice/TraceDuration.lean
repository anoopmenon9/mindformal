import MindFormal.Chapters.Ch17.A640Settings.NativeTrace
import MindFormal.Run.A640Settings.SmoothTracePair
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory A640Settings
open scoped NNReal

/-- The actual changed-activity history remains in the duration comparison:
its strict reversal tests and finite error bound follow from the two native
filters. Both complete old/new-goal examples are also available with
arbitrarily high finite confidence and positive original amplitudes, showing
opposite support directions rather than an unconditional useful-duration
order. Neither comparison replaces activity by a held path. -/
@[clause "23.8" 25]
theorem result_23_8_25_L646 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Native.Coord) (hB : CompletedEquationGround B) :
    (∀ fresh : Bool,∀ p>0,Native.TraceExperimentClaim B hB fresh p) ∧
    ∀ (N m : ℕ) (A Λ : Type) [Fintype A] [Fintype Λ]
      (long short : PhysicalGlobalData N m A Λ) (i : Fin N) (l : Λ) (t : ℝ),0≤t →
      mindTrace (long.state 0) i l=mindTrace (short.state 0) i l →
      let K := (Real.exp (-long.data.rate l*t)*mindTrace (short.state 0) i l+
        long.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-long.data.rate l*(t-s))*mindActivity (short.state s) i))-
        (Real.exp (-short.data.rate l*t)*mindTrace (short.state 0) i l+
        short.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-short.data.rate l*(t-s))*mindActivity (short.state s) i))
      let F := long.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-long.data.rate l*(t-s))*
        (mindActivity (long.state s) i-mindActivity (short.state s) i))
      (mindTrace (short.state t) i l < mindTrace (long.state t) i l ↔ -K<F) ∧
      (mindTrace (long.state t) i l < mindTrace (short.state t) i l ↔ F < -K) ∧
      ∀ D,(∀ s ∈ Icc 0 t,|mindActivity (long.state s) i-mindActivity (short.state s) i|≤D) →
        (K>(1-Real.exp (-long.data.rate l*t))*D →
          mindTrace (short.state t) i l < mindTrace (long.state t) i l) ∧
        (K < -(1-Real.exp (-long.data.rate l*t))*D →
          mindTrace (long.state t) i l < mindTrace (short.state t) i l) := by
  refine ⟨Native.result_19_69_1_L646 B hB,?_⟩
  intro N m A Λ _ _ long short i l t ht hs
  exact trace_feedback_reversal long short i l ht hs

end
end MindFormal.A641Practice
