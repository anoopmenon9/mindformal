import MindTag
import MindFormal.Example.A641Awareness.ZeroDrift

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology UnconfinedLearning
open scoped NNReal

/-- A complete positive-noise native counterexample to the proposed
inferences from zero continuous drift. Its actual entering action is selected
internally. Giving that word incompatible truth/interpretation labels leaves
the same physical experiment, since these labels are not physical inputs.
Neither calibration nor semantic agreement follows from the drift equation. -/
@[clause "21.11" 31]
theorem result_21_11_31_L645 {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (∀ᵐ ω ∂G.μ,assembledDrift (global ε hε G hG ω).data
      ((global ε hε G hG ω).input 0) ((global ε hε G hG ω).pulse 0)
      ((global ε hε G hG ω).state 0)=0) ∧
    (∀ start : EquationStart G 1 2 Unit Unit,∀ t : ℝ≥0,0<t →
      ¬ IdentDistrib (fun ω ↦ contrast (start.state ω).val)
        (fun ω ↦ contrast ((enteringGlobal ε hε G hG start ω).state t)) G.μ G.μ) ∧
    (∀ᵐ ω ∂G.μ,∀ z : MindState (Fin 1) 2 Unit Unit,
      ¬ Tendsto (fun t : ℝ ↦ (global ε hε G hG ω).state t) atTop (𝓝 z)) ∧
    (∀ ω (H : ℝ≥0),((((global ε hε G hG ω).native H false).search 0).event)=some (0,0)) ∧
    ∃ senderMeaning receiverMeaning : Fin 1 → Bool,
      senderMeaning 0≠true ∧ senderMeaning 0≠receiverMeaning 0 := by
  exact ⟨ZeroDrift.actual_entering_drift ε hε G hG,
    fun start t ht ↦ entering_not_stationary ε hε G hG start t ht,
    ZeroDrift.no_state_limit ε hε G hG,ZeroDrift.first_act ε hε G hG,
    (fun _ ↦ false),(fun _ ↦ true),by decide,by decide⟩

end
end MindFormal.A641Awareness
