import MindFormal.Example.A617PaperConsumers.FormationAdmission
import MindFormal.Run.StateOwn

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def experimentWorld (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (H : ℝ≥0)
    (W : ConstructedWorld (mind ε s) B) : StateExperiment Ω 6 2 Unit Unit Coord where
  mind := mind ε s
  admission := admitted hε hs
  ground := B
  completed := hB
  world := W
  start := ⟨fun _ ↦ start, measurable_const⟩
  start_sq := by let := B.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ s
  bound_pos := fun _ ↦ hs
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [mind, RationalMind.toInstance, base, loading, sq_nonneg, apply_ite]

end
end MindFormal.A617PaperConsumers.Formation
