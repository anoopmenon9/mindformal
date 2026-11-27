/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Example.CompanionAttention.FlatGain

/-! The strict-gain inference is false even at actual complete residuals. -/

namespace MindFormal.CompanionAttention
noncomputable section

/-- 04.30.5: an explicitly admitted positive-noise instance has two
matched physical nonvalue states with strictly larger absolute III surprise
in every element and horizon, yet exactly equal gain. No noise-free mind,
assigned surprise variable or strict monotonicity premise is used. -/
@[clause "04.30" 5]
theorem result_04_30_5 :
    ∃ (I : EquationInstance 1 1 Unit Unit (Fin 3))
      (sL sH : MindState (Fin 1) 1 Unit Unit),
      InstanceAdmission I ∧ PhysicalMindState sL ∧ PhysicalMindState sH ∧
      mindActivity sL = mindActivity sH ∧ mindRelation sL = mindRelation sH ∧
      mindTrace sL = mindTrace sH ∧
      (∀ t b, |assembledResidual I.drift 0 sL t b| <
        |assembledResidual I.drift 0 sH t b|) ∧
      I.gain (fun t b ↦ |assembledResidual I.drift 0 sH t b|) =
        I.gain (fun t b ↦ |assembledResidual I.drift 0 sL t b|) := by
  exact flat_gain_counterexample

end
end MindFormal.CompanionAttention
