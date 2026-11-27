import MindFormal.Example.CompanionFoundations.StructuralDependence
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 02.7.2. An admitted constant-loading native counterexample, on the
original ground's increments after a fixed cut. Its full II/D4 structural
integral and original structural innovation are not independent at a derived
bounded stopping time. The constructed run retains III, both native clocks,
the strict-past causal world, and activity reflection only at zero. The
nontrivial event follows from D4's positive initial derivative and the
Gaussian law; neither a realized event nor dependence is a premise. -/
@[clause "02.7" 2]
theorem result_02_7_2 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    InstanceAdmission cornerInstance ∧
    (dependenceData G hG).toPhysicalNoiseData.EvaluatedCompleteRun ∧
    (∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0, ∀ c,
      (dependenceGlobal G hG ω).state t (structuralCoordinate c) -
        dependenceState (structuralCoordinate c) =
          structuralIntegral G hG t ω c + structuralInnovation G t ω c) ∧
    ∃ n : ℕ,
      IsStoppingTime (afterOne G).filtration
        (fun ω ↦ (dependenceStop G n ω : WithTop ℝ≥0)) ∧
      (∀ ω, dependenceStop G n ω ≤ dependenceTime n) ∧
      ¬ IndepFun (fun ω ↦ structuralIntegral G hG (dependenceStop G n ω) ω)
        (fun ω ↦ structuralInnovation G (dependenceStop G n ω) ω) G.μ :=
  ⟨corner_admission, dependence_native G hG, dependence_increment G hG,
    native_structural_dependence G hG⟩

end
end MindFormal.CompanionFoundations
