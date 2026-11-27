import MindFormal.Example.A595Carried.CT1Path
import MindFormal.Run.A595Carried.Episodes

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample AccessibleOutcome
open scoped NNReal

variable {N : ℕ}

def physicalProgram (u : ℝ → Fin N → ℝ) (hu : Measurable u) (U : ℝ)
    (hU : 0 ≤ U) (hb : ∀ t,‖u t‖ ≤ U) (hn : ∀ t,0 ≤ u t) : InputProgram N where
  read := fun p ↦ u p.1
  measurable := hu.comp measurable_fst
  bound := U
  bound_nonneg := hU
  bounded := fun p ↦ hb p.1
  nonnegative := fun p ↦ hn p.1

variable {Ω : Type*} [MeasurableSpace Ω]

def inputSetting (H : ℝ≥0) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (u : ℝ → Fin N → ℝ) (hu : Measurable u) (U : ℝ) (hU : 0 ≤ U)
    (hb : ∀ t,‖u t‖ ≤ U) (hn : ∀ t,0 ≤ u t)
    (S : PhysicalState N 1 Unit Unit) : ConstantSetting H Ω N 1 Unit Unit where
  mind := mind N P e
  admission := admission N P he
  noise := constantNoise N P e
  ground := G
  complete := hG
  world := (physicalProgram u hu U hU hb hn).world (mind N P e) G (by
    intro p i hi
    exact (hi (by simp [mind,RationalMind.toInstance,rationalData])).elim)
  start := S
  input := u
  measurable_input := hu
  inputBound := U
  bound_nonneg := hU
  bounded_input := fun t _ ↦ hb t
  nonnegative_input := fun t _ ↦ hn t
  empty_input := Filter.Eventually.of_forall fun _ _ _ ↦ rfl
  loading := scalarLoading N he
  loading_eq := loading_eq N P he

end
end MindFormal.A595Carried.CT1
