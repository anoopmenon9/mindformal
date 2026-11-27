import MindFormal.Example.A617Settling.EmpiricalRegime
import MindFormal.Tools.A617Settling.PhaseMixtures
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The constructed continuous components mix to the original stationary native law. -/
namespace MindFormal.A617Settling
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance : Nonempty (NativeSample A) :=
  ⟨((fun _ ↦ emptyCurrentMind 1 2 Unit Unit, fun _ ↦ false), fun _ ↦ 0)⟩

abbrev continuousComponentKernel (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (π : ProbabilityMeasure (A595Continuing.GroupState A)) :=
  FlowAverage.phaseKernel (nativeShift ε hε G complete) (componentKernel ε hε G complete π)

theorem continuousComponentKernel_mixture (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (π : ProbabilityMeasure (A595Continuing.GroupState A))
    (hπ : FullStateInvariant ε hε G complete π) :
    continuousComponentKernel ε hε G complete π ∘ₘ
      (stationarySampleLaw ε hε G complete π).map
        (ErgodicComponents.factor (nativeShift ε hε G complete 1)) =
      stationarySampleLaw ε hε G complete π := by
  rw [continuousComponentKernel,
    FlowAverage.phaseKernel_comp (nativeShift_joint_measurable ε hε G complete),
    componentKernel_mixture]
  exact FlowAverage.phaseLaw_eq_of_preserves
    (nativeShift_joint_measurable ε hε G complete)
    (nativeShift_preserves ε hε G complete π hπ)

end
end MindFormal.A617Settling
