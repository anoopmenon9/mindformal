import MindTag
import MindFormal.Example.A641Awareness.TraceNonorder
import MindFormal.Chapters.Ch18.A641Awareness.HorizonNonorder
import MindFormal.Chapters.Ch18.A641Awareness.ElapsedNonorder

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Faster original traces, longer horizons and more elapsed time have
no universal later-membership order. Both parameter directions have actual
nonnull witnesses, and one full native elapsed path enters then leaves.
All three use complete native continuations and positive original noise;
no matched-state sign is substituted for a later membership comparison. -/
@[clause "23.6" 48]
theorem result_23_6_48_L645 (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (hbar : P.awareness=1) :
    (∀ b : Bool,∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (traceBelow P b) G hG (traceX b) (traceR b) (traceW b) 0 ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (traceAbove P b) G hG (traceX b) (traceR b) (traceW b) 0 ω) q).state
          (1/((n:ℝ)+1))) 0}) ∧
    (∀ b : Bool,∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (horizonBelow P b) G hG 2 2 (horizonRelation b) (horizonValues b) ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (horizonAbove P b) G hG 2 2 (horizonRelation b) (horizonValues b) ω) q).state
          (1/((n:ℝ)+1))) 0}) ∧
    0 < G.μ {ω |
      mindActivity ((ZeroTargets.global P G hG 0 0 ω).state 0) 0 < P.awareness ∧
      (P.awareness:ℝ) ≤ mindActivity ((ZeroTargets.global P G hG 0 0 ω).state 1) 0 ∧
      mindActivity ((ZeroTargets.global P G hG 0 0 ω).state 2) 0 < P.awareness} :=
  ⟨trace_membership_both_directions P G hG,horizon_membership_both_directions P G hG,
    result_23_6_60_L645 P G hG 0 hbar⟩

end
end MindFormal.A641Awareness.ParameterFamily
