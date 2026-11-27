import MindFormal.Example.ReceptionExtension.OldLaw
import MindFormal.Equations.ValueUnits
import MindFormal.Equations.ReadRecalibration

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set
open scoped NNReal

/-- A reception identity preserved by every displayed unit and read
transport. It tests only two arguments of the actual primitive drive. -/
def receptionIdentity (I : EquationInstance 2 2 Unit Unit Coord) : Prop :=
  I.drive 3 0 0=(3/2)*I.drive 2 0 0

theorem receptionIdentity_base (ε h : ℝ) : receptionIdentity (mind 0 ε h) := by
  norm_num [receptionIdentity,mind,drive,mass,ChoicePreparations.Cycle.mass,Saturation.ratio]

theorem receptionIdentity_unit (I : EquationInstance 2 2 Unit Unit Coord)
    (a : ℝ) (ha : 0<a) (hi : receptionIdentity I) :
    receptionIdentity (UnitTransport.rescale I a ha) := by
  change a*I.drive 3 0 (a • (0:Fin 2 → Unit → ℝ))=
    (3/2)*(a*I.drive 2 0 (a • (0:Fin 2 → Unit → ℝ)))
  simp only [smul_zero]
  change I.drive 3 0 0=(3/2)*I.drive 2 0 0 at hi
  rw [hi]
  ring

theorem receptionIdentity_value (I : EquationInstance 2 2 Unit Unit Coord)
    (a : Fin 2 → ℝ) (hi : receptionIdentity I) :
    receptionIdentity (ValueUnits.rescale I a) := by
  have hz : ValueUnits.values (fun b ↦ (a b)⁻¹) (0:Fin 2 → Unit → ℝ)=0 := by
    funext b t
    simp [ValueUnits.values]
  change I.drive 3 0 (ValueUnits.values (fun b ↦ (a b)⁻¹) 0)=
    (3/2)*I.drive 2 0 (ValueUnits.values (fun b ↦ (a b)⁻¹) 0)
  rw [hz]
  exact hi

theorem receptionIdentity_read (I : EquationInstance 2 2 Unit Unit Coord)
    (hO hY : ℝ → ℝ) (hOL : LocallyLipschitz (hO ∘ I.reads.output))
    (hYL : LocallyLipschitz (hY ∘ I.reads.attention)) (hi : receptionIdentity I) :
    receptionIdentity (ReadRecalibration.recalibrate I hO hY hOL hYL) := hi

/-- Arbitrarily long compositions of the displayed transformations
preserve the tested reception identity. Allowing even nonpositive value
rescalings and nonmonotone regular read changes makes the exclusion stronger. -/
theorem orbit_identity (ε h : ℝ) (J : EquationInstance 2 2 Unit Unit Coord)
    (path : Relation.ReflTransGen (fun I J : EquationInstance 2 2 Unit Unit Coord ↦
      (∃ a ha, J=UnitTransport.rescale I a ha) ∨
      (∃ a, J=ValueUnits.rescale I a) ∨
      (∃ hO hY hOL hYL, J=ReadRecalibration.recalibrate I hO hY hOL hYL))
      (mind 0 ε h) J) : receptionIdentity J := by
  induction path with
  | refl => exact receptionIdentity_base ε h
  | @tail I J _ step ih =>
    rcases step with ⟨a,ha,rfl⟩ | ⟨a,rfl⟩ | ⟨hO,hY,hOL,hYL,rfl⟩
    · exact receptionIdentity_unit I a ha ih
    · exact receptionIdentity_value I a ih
    · exact receptionIdentity_read I hO hY hOL hYL ih

/-- The old-range extension lies outside the entire displayed transport
orbit, even after taking arbitrary finite compositions. Its old records are
nevertheless equal by old_instrument_law; input reception remains free. -/
theorem reception_outside_orbit (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0<γ) :
    ¬Relation.ReflTransGen (fun I J : EquationInstance 2 2 Unit Unit Coord ↦
      (∃ a ha, J=UnitTransport.rescale I a ha) ∨
      (∃ a, J=ValueUnits.rescale I a) ∨
      (∃ hO hY hOL hYL, J=ReadRecalibration.recalibrate I hO hY hOL hYL))
      (mind 0 ε h) (family ell γ ε h hell) := by
  intro hp
  have hi := orbit_identity ε h _ hp
  norm_num [receptionIdentity,family,UnitTransport.rescale,mind,drive,mass,
    ChoicePreparations.Cycle.mass,Saturation.ratio] at hi
  nlinarith [mul_pos hell hγ]

end
end MindFormal.ReceptionExtension
