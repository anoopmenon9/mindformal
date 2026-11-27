import MindFormal.Run.AssembledContinuation
import MindFormal.Equations.AssembledRegularity
import MindFormal.Tools.ReflectedExit
set_option linter.style.header false

/-!
02.12: actual fixed-history, fixed-mode I--III/D4 nonexplosion from primitive
coefficient conditions. The cutoff is removed by two successive path bounds;
no global growth condition on the assembled field is imposed. The stochastic
application is restricted to constant additive amplitudes. Native records and
the measurable world/run construction remain separate obligations.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

/-- 02.12: constant-amplitude fixed-mode no explosion for the complete
I--III/D4 coefficient map. Hypotheses are finite coordinates, H>=0, primitive
MindCoefficientRegularity, measurable input/mode arrays with finite-horizon
bounds U>=0 and 1, any start and continuous additive driver. The assembled
ordinary-floor integral equation has a unique continuous solution on all
[0,H]. Its first block is bounded independently of W/v; compact presence
bounds and both learning equations give the second bound. All coefficient
hypotheses are checked from primitives. No global growth, solution, a priori
state bound or nonexplosion certificate is assumed. Physical initial values
and zero-start driver are needed separately to identify the initial state. -/
theorem assembledDrift_nonexplosion (d : MindDriftData C n T Λ)
    (hd : MindCoefficientRegularity d) {H U : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (u q : ℝ → C → ℝ) (hu : Measurable u) (hq : Measurable q)
    (hub : ∀ t ∈ Icc 0 H, ‖u t‖ ≤ U) (hqb : ∀ t ∈ Icc 0 H, ‖q t‖ ≤ 1)
    (start : MindState C n T Λ) (w : C(HorizonTime H, MindState C n T Λ)) :
    let hb := assembledDrift_localDriftOn d hd hU u q hu hq hub hqb
    ∃! x : C(HorizonTime H, MindState C n T Λ),
      timeReflectedPicard hH mindFloor (fun t s ↦ assembledDrift d (u t) (q t) s)
        (localDrift_integrable hH hb) start w x = x := by
  let hb := assembledDrift_localDriftOn d hd hU u q hu hq hub hqb
  apply localDrift_staged_nonexplosion hH mindBaseCoordinate mindFloor hb
    (show 0 ≤ d.activity.ν + 2 * ‖d.rate‖ by have := d.activity.ν_pos; positivity)
    (fun t _ s ↦ assembledBase_growth d (u t) (q t) s)
  intro A hA
  obtain ⟨L,hL,hg⟩ := assembled_bounded_base_growth d hd hU hA
  exact ⟨L,hL,fun t ht s hs ↦ hg (u t) (q t) s (hub t ht) (hqb t ht) hs⟩

end
end MindFormal
