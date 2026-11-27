import MindTag
import MindFormal.Chapters.Ch11.RoleNoDemo
set_option linter.style.header false

/-! L70 handoff: two complete experiments, with the same native answer
instrument and original positive-noise mind. No receiver identity is used
as a substitute for the actual answer/copy events. -/
namespace MindFormal.PageReductions
noncomputable section
open Set MeasureTheory PageRole PageFamily
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The told arm retains the literal words and novel argument but omits
address demonstrations. The taught arm adds the source's demonstrations.
The same query asks for the new consequent through an actual selected
address and literal copy. Silence is failure under this common convention. -/
theorem told_taught_pair (π : Equiv.Perm (Fin 11))
    (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B) :
    (type_of% (no_demo_guarantee π B hB)) ∧
    (type_of% (concrete_role_guarantee π B hB true (ε := 0) le_rfl)) :=
  ⟨no_demo_guarantee π B hB, concrete_role_guarantee π B hB true (ε := 0) le_rfl⟩

end
end MindFormal.PageReductions
