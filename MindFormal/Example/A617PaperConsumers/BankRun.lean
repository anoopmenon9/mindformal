import MindFormal.Example.A617PaperConsumers.BankAdmission
import MindFormal.Run.StateOwn

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def zeroState : PhysicalState 32 2 (Fin 2) Unit := ⟨0, by
  constructor <;> intros <;> simp [mindActivity, mindTrace]⟩

def experimentWorld (s : ℝ) (hs : 0 < s)
    (G : EquationGround Ω (Coord)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (mind s) G) : StateExperiment Ω 32 2 (Fin 2) Unit (Coord) where
  mind := mind s
  admission := admitted hs
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ zeroState, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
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
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
