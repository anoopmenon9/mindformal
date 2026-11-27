import MindFormal.Example.CompanionNativeSupport.ReleaseFamily
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set Filter MeasureTheory ReleaseDeadline
open scoped Topology

/-- 08.20.2. At the original shared start, amplitude, gain, C=600 cue and
.21 horizon, every nonidentical interior marginal-preserving coupling gives
exactly half-event disagreement for the inclusive reference-release query,
in both native races. All 108 innovations, full II/III/D4 and moving focus
remain. One good-event family supports this identity and the complete state
and matched first/second-time limit; total disagreement differs from one
half by at most half the explicit escape probability. No event pattern,
successful path, atom-free time or exchangeability is an added hypothesis. -/
@[clause "08.20" 2]
theorem result_08_20_2 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Bool × ReleaseDeadline.Coord))
    (hG : CompletedEquationGround G) :
    ∃ E : CouplingParameter → Set Ω,
      (∀ c, MeasurableSet (E c) ∧ G.μ.real (E c)ᶜ ≤ 567/10^6 ∧
        ∀ ω ∈ E c, PairedGood G hG c ω) ∧
      (∀ c, -1 < c.val ∧ c.val < 1 → ∀ race,
        let D := {ω | referenceDisagreement
          ((experiment (coupledGround G identicalParameter)
            (coupledGround_completed G hG identicalParameter)).supportHistory ω)
          ((experiment (coupledGround G c)
            (coupledGround_completed G hG c)).supportHistory ω) race}
        G.μ.real (D ∩ E c) = G.μ.real (E c)/2 ∧
          |G.μ.real D-1/2| ≤ G.μ.real (E c)ᶜ/2) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto
        (fun c ↦ G.μ.real {ω | ω ∈ E c ∧ δ ≤
          ‖nativeObservation (coupledGround G c) (coupledGround_completed G hG c) ω -
            nativeObservation (coupledGround G identicalParameter)
              (coupledGround_completed G hG identicalParameter) ω‖})
        (𝓝 identicalParameter) (𝓝 0) := native_reference_family G hG

end
end MindFormal.CompanionNativeSupport
