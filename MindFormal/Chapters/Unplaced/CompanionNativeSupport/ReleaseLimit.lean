import MindFormal.Example.CompanionNativeSupport.ReleaseLimit
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set Filter MeasureTheory ReleaseDeadline
open scoped Topology

/-- 08.20.1. At the original shared start, loading, gain, full II/III/D4,
moving focus, both native clocks and fixed C cue through .21, the complete
compact-state and matched first/second times converge in probability on
certified paired innovation tubes as the declared coupling tends to identity.
The norm is the maximum of the uniform full-state and four time errors;
all 108 scaled marginal innovations are retained and priced. -/
@[clause "08.20" 1]
theorem result_08_20_1 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Bool × ReleaseDeadline.Coord))
    (hG : CompletedEquationGround G) :
    ∃ E : CouplingParameter → Set Ω,
      (∀ c, MeasurableSet (E c) ∧ G.μ.real (E c)ᶜ ≤ 567 / 10 ^ 6 ∧
        ∀ ω ∈ E c, PairedGood G hG c ω) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto
        (fun c ↦ G.μ.real {ω | ω ∈ E c ∧ δ ≤
          ‖nativeObservation (coupledGround G c) (coupledGround_completed G hG c) ω -
            nativeObservation (coupledGround G identicalParameter)
              (coupledGround_completed G hG identicalParameter) ω‖})
        (𝓝 identicalParameter) (𝓝 0) := native_good_observation_limit G hG

end
end MindFormal.CompanionNativeSupport
