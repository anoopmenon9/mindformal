import MindFormal.Example.A617Judgment.SupportAdmission
import MindFormal.Run.OwnLoading
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)
namespace Parameters

theorem loading_rowSq (z : InstanceArguments (d + 3) 2 Unit Unit) (c : Coord d) :
    (∑ j, (P.loading z c j)^2) = (P.loading z c c)^2 := by
  rcases c with c | (c | (c | c)) <;> simp [loading]

def zeroState : PhysicalState (d + 3) 2 Unit Unit := ⟨0,by
  constructor <;> intros <;> simp [mindActivity,mindTrace]⟩

def experimentWorld {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Coord d)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld P.mind G) :
    StateExperiment Ω (d + 3) 2 Unit Unit (Coord d) where
  mind := P.mind
  admission := P.admission
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ zeroState,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ P.noiseCeiling
  bound_pos := fun _ ↦ P.noiseCeiling_pos
  amp_bound := by
    intro c z _ _ _
    change (∑ j, (P.loading z c j)^2) ≤ P.noiseCeiling^2
    rw [P.loading_rowSq]
    have hh := abs_le.mp (P.loading_bound z c c)
    nlinarith [P.noiseCeiling_pos]

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
