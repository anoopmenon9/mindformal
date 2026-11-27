/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.LearnedInstance

/-! An admitted constant-gain counterexample to a strict gain inference.
The two surprises below are computed by the complete III residual. -/

namespace MindFormal.CompanionAttention
noncomputable section

def flatGainState (v : ℝ) : MindState (Fin 1) 1 Unit Unit :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1)
    (Sum.elim (fun _ ↦ v) (fun _ ↦ 1)))

theorem flatGainState_physical (v : ℝ) : PhysicalMindState (flatGainState v) := by
  constructor <;> intros <;> norm_num [flatGainState, mindActivity, mindTrace]

theorem flat_gain_actual_residual (v : ℝ) :
    assembledResidual (learnedInstance 1).drift 0 (flatGainState v) () 0 = -v := by
  simp [assembledResidual, assembledPresenceRate, learnedInstance, baseInstance,
    EquationInstance.drift, mindTrace, mindActivity, mindValue, flatGainState]

theorem flat_gain_counterexample :
    ∃ (I : EquationInstance 1 1 Unit Unit (Fin 3))
      (sL sH : MindState (Fin 1) 1 Unit Unit),
      InstanceAdmission I ∧ PhysicalMindState sL ∧ PhysicalMindState sH ∧
      mindActivity sL = mindActivity sH ∧ mindRelation sL = mindRelation sH ∧
      mindTrace sL = mindTrace sH ∧
      (∀ t b, |assembledResidual I.drift 0 sL t b| <
        |assembledResidual I.drift 0 sH t b|) ∧
      I.gain (fun t b ↦ |assembledResidual I.drift 0 sH t b|) =
        I.gain (fun t b ↦ |assembledResidual I.drift 0 sL t b|) := by
  refine ⟨learnedInstance 1, flatGainState 0, flatGainState 1,
    learned_admission 1 (by norm_num), flatGainState_physical 0,
    flatGainState_physical 1, rfl, rfl, rfl, ?_, rfl⟩
  intro t b
  have ht : t = () := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst t
  subst b
  rw [flat_gain_actual_residual, flat_gain_actual_residual]
  norm_num

end
end MindFormal.CompanionAttention
