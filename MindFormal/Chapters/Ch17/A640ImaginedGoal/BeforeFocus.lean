import MindFormal.Run.A640ImaginedGoal.ClosedLoop
import MindFormal.Run.A640ImaginedGoal.ExtendedFamily
import MindTag
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- 19.68.3; L644. P: two well-posed native continuations of the declared
pulse family on the same original Brownian ground, initial state, physical
IV/V reads, pauses and strict-past causal world program. The common original
loading may depend on state, input and pulse. H: each continuation satisfies
its own actual input and empty-history pulse equations; the native inputs
are progressive and locally bounded, with the usual completed filtration.
C: both full trajectories agree through first focus (including its time),
and the actual first focus records coincide. No cross-run equality of
inputs, actions, paths, focus times or winners is assumed. The comparison
stops at the first differing action as well as both first focuses and derives
record agreement from uniqueness on the same original innovations. The
physical-domain coefficient extensions agree at zero pulse internally.
Finite original sources, every state coordinate and the ordinary activity
floor are retained; this is not a constant-noise construction. -/
@[clause "19.68" 3]
theorem result_19_68_3_L644 {Ω V Λ J : Type*} {N n : ℕ}
    [mΩ : MeasurableSpace Ω] [Fintype V] [Fintype Λ] [Finite J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    [ℱ.IsRightContinuous] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : BrownianFiltration μ ℱ B}
    (d : MindDriftData (Fin N) n V Λ) (F : (Fin n → V → ℝ) → ℝ)
    (low high : ℝ) (loading : NativeHSLoading (Fin N) n V Λ J)
    {H : ℝ≥0} {s₀ : Ω → MindState (Fin N) n V Λ}
    {u q v p : ℝ≥0 → Ω → Fin N → ℝ}
    (r : NativeInputRealization (extendMindData (pulseData d F low)) loading hB H s₀ u q)
    (r' : NativeInputRealization (extendMindData (pulseData d F high)) loading hB H s₀ v p)
    (reads : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
    (world : ℝ≥0 → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hinput : ∀ᵐ ω ∂μ, ∀ t ≤ H, u t ω = world t
      (actionPast t (procRecord reads pause hp r.continuous H ω false)) ω)
    (hinput' : ∀ᵐ ω ∂μ, ∀ t ≤ H, v t ω = world t
      (actionPast t (procRecord reads pause hp r'.continuous H ω false)) ω)
    (hmode : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ≥0 ∂timeMeasure, t ≤ H → q t ω =
      historyPulse (pause true) (procRecord reads pause hp r.continuous H ω true) t)
    (hmode' : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ≥0 ∂timeMeasure, t ≤ H → p t ω =
      historyPulse (pause true) (procRecord reads pause hp r'.continuous H ω true) t) :
    ∀ᵐ ω ∂μ,
      (procRecord reads pause hp r.continuous H ω true).val 0 =
        (procRecord reads pause hp r'.continuous H ω true).val 0 ∧
      ∀ t : ℝ≥0, t ≤ H → (t : WithTop ℝ≥0) ≤
          focusStop reads pause hp r.continuous H ω → r.path t ω = r'.path t ω :=
  native_prefocus r r' (extended_unfocused d F low high) reads pause hp world
    hu hv hlocalu hlocalv hnull hinput hinput' hmode hmode'

end
end MindFormal.A640ImaginedGoal
