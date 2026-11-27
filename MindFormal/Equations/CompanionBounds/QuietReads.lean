/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.AdmittedMind

/-! An admitted read choice that separates raw activity from both native
behavioral triggers. Every drift primitive and original noise row is retained. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set

/-- Quiet monotone reads, positive bars, and every output port enabled. -/
def quietReads (N n : ℕ) (V : Type*) : PhysicalNativeReads N n V where
  attention := ContinuousMap.const _ 0
  output := ContinuousMap.const _ 0
  outputs := fun _ ↦ true
  awarenessBar := 1
  attentionBar := 1
  actionBar := 1

def withQuietReads {N n : ℕ} {V Λ J : Type*}
    (I : EquationInstance N n V Λ J) : EquationInstance N n V Λ J :=
  {I with reads := quietReads N n V}

/-- Non-strict monotonicity permits constant reads. No successful or quiet
run is postulated: these are primitive admission checks before construction. -/
theorem quietReads_admission {N n : ℕ} {V Λ J : Type*}
    [Fintype V] [Fintype Λ] [Fintype J]
    {I : EquationInstance N n V Λ J} (hI : InstanceAdmission I) :
    InstanceAdmission (withQuietReads I) := by
  refine {hI with
    awareness_nonnegative := by norm_num [withQuietReads, quietReads]
    attention_bounded_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    output_bounded_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    attention_lipschitz := (LipschitzWith.const _).locallyLipschitz
    output_lipschitz := (LipschitzWith.const _).locallyLipschitz
    attention_growth := ⟨0, le_rfl, fun _ ↦ by simp [withQuietReads, quietReads]⟩
    output_growth := ⟨0, le_rfl, fun _ ↦ by simp [withQuietReads, quietReads]⟩
    attention_activity_monotone := fun _ _ _ _ ↦ le_rfl
    output_activity_monotone := fun _ _ _ _ ↦ le_rfl
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    output_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl) }

end
end MindFormal.CompanionBounds
