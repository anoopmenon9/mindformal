import MindFormal.Run.A640Settings.SmoothTracePair
import MindFormal.Run.A640Settings.TraceForecast
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {C T : Type*} {n : ℕ} [Fintype C] [Finite T]

/-- MS6.2 differentiates the full I--III/D4 comparison at the common
zero-bank start. It gives every differentiated rival coefficient, and
the goal's exact opposite signs above/below its stored trace. The
complete forecast and both writers remain those of MS6.3. The last
conjunct is the actual native filter's finite reversal test, including
the full changed-activity remainder and its envelope. -/
@[clause "19.69" 3]
theorem result_19_69_3_L646 {d : MindDriftData C n T Unit} {rate ζ : ℝ} {i : C}
    {u q : ℝ → C → ℝ} {hi lo : ℝ → MindState C n T Unit}
    (P : SmoothTracePair d rate ζ i u q hi lo) (hζ : 0<ζ) (hrate : rate<d.rate ()) :
    HasDerivAt (fun t ↦ mindTrace (hi t) i ()-mindTrace (lo t) i ())
      ((rate-d.rate ())*(mindActivity (lo 0) i-mindTrace (lo 0) i ())) 0 ∧
    (∀ j,0<assembledInputs d (u 0) (q 0) (lo 0) j /
        pool d.activity.σ (assembledInputs d (u 0) (q 0) (lo 0))-d.activity.g →
      HasDerivAt (fun t ↦ deriv (fun s ↦ mindActivity (hi s) j) t-
        deriv (fun s ↦ mindActivity (lo s) j) t) (P.coefficient j) 0) ∧
    ((0<P.coefficient i ↔ mindActivity (lo 0) i < mindTrace (lo 0) i ()) ∧
      (P.coefficient i<0 ↔ mindTrace (lo 0) i () < mindActivity (lo 0) i)) ∧
    ∀ (N m : ℕ) (A Λ : Type) [Fintype A] [Fintype Λ]
      (long short : PhysicalGlobalData N m A Λ) (k : Fin N) (l : Λ) (t : ℝ),0≤t →
      mindTrace (long.state 0) k l=mindTrace (short.state 0) k l →
      let K := (Real.exp (-long.data.rate l*t)*mindTrace (short.state 0) k l+
        long.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-long.data.rate l*(t-s))*mindActivity (short.state s) k))-
        (Real.exp (-short.data.rate l*t)*mindTrace (short.state 0) k l+
        short.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-short.data.rate l*(t-s))*mindActivity (short.state s) k))
      let F := long.data.rate l*(∫ s in (0:ℝ)..t,Real.exp (-long.data.rate l*(t-s))*
        (mindActivity (long.state s) k-mindActivity (short.state s) k))
      (mindTrace (short.state t) k l < mindTrace (long.state t) k l ↔ -K<F) ∧
      (mindTrace (long.state t) k l < mindTrace (short.state t) k l ↔ F < -K) ∧
      ∀ D,(∀ s ∈ Icc 0 t,|mindActivity (long.state s) k-mindActivity (short.state s) k|≤D) →
        (K>(1-Real.exp (-long.data.rate l*t))*D →
          mindTrace (short.state t) k l < mindTrace (long.state t) k l) ∧
        (K < -(1-Real.exp (-long.data.rate l*t))*D →
          mindTrace (long.state t) k l < mindTrace (short.state t) k l) := by
  refine ⟨P.trace_tangent,P.acceleration,P.goal_coefficient_sign hζ hrate,?_⟩
  intro N m A Λ _ _ long short k l t ht hs
  exact trace_feedback_reversal long short k l ht hs

end
end MindFormal.A640Settings
