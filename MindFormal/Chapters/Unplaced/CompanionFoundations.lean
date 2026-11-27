import MindFormal.Chapters.Unplaced.CompanionFoundations.Continuation
import MindFormal.Chapters.Unplaced.CompanionFoundations.Algebra
import MindFormal.Chapters.Unplaced.CompanionFoundations.CoefficientConsumers
import MindFormal.Chapters.Unplaced.CompanionFoundations.Writers
import MindFormal.Chapters.Unplaced.CompanionFoundations.Laws
import MindFormal.Chapters.Unplaced.CompanionFoundations.Dependence
import MindFormal.Example.CompanionFoundations.ConditionalWorld
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set

/-- 07.5.1. Two positive-mass conditional histories in one constructed
causal world have the same complete physical start, hence the same observed
coordinate, but different future native receipt laws. The retained bit is
known at the initial cut and both conditional events have derived positive
mass. Both clocks, all II/III/D4, original source increments and activity-only
reflection remain live. No continuation distribution is supplied. -/
@[clause "07.5" 1]
theorem result_07_5_1 {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) :
    A771GlobalWellPosed.IsOwnRun (cornerStart (afterOne G)) corner_admission
      (afterOne_complete G hG) (conditionalWorld G) (conditionalRun G hG) ∧
    (∀ᵐ ω ∂G.μ, conditionalRun G hG 0 ω = cornerState) ∧
    G.μ (pastCoin G) ≠ 0 ∧ G.μ (pastCoin G)ᶜ ≠ 0 ∧
    conditionalReadLaw G.μ (pastCoin G) (conditionalFutureRead G hG) = Measure.dirac 1 ∧
    conditionalReadLaw G.μ (pastCoin G)ᶜ (conditionalFutureRead G hG) = Measure.dirac 0 ∧
    conditionalReadLaw G.μ (pastCoin G) (conditionalFutureRead G hG) ≠
      conditionalReadLaw G.μ (pastCoin G)ᶜ (conditionalFutureRead G hG) :=
  ⟨conditionalRun_native G hG, conditionalRun_initial G hG,
    native_conditional_world_laws G hG⟩

end
end MindFormal.CompanionFoundations
