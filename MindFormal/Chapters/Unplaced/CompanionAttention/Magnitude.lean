/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Equations.CompanionAttention.Magnitude

/-! The instantaneous assertion V1, at matched complete physical states. -/

namespace MindFormal.CompanionAttention
noncomputable section

/-- 04.29.1: for every admitted instance, componentwise larger absolute
values of one content, at the same input, binary attention, activities,
relations, traces and other values, weakly raise its actual I target and
weakly lower every rival's target in the full pool. The signs of the
changed values are unrestricted. This asserts no later winner. -/
@[clause "04.29" 1]
theorem result_04_29_1 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (admitted : InstanceAdmission I)
    (u q : Fin N → ℝ) (sL sH : MindState (Fin N) n T Λ) (i : Fin N)
    (hu : ∀ j, 0 ≤ u j) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ))
    (hx : mindActivity sL = mindActivity sH)
    (hW : mindRelation sL = mindRelation sH)
    (hr : mindTrace sL = mindTrace sH)
    (hv : ∀ j, j ≠ i → mindValue sL j = mindValue sH j)
    (hi : ∀ b t, |mindValue sL i b t| ≤ |mindValue sH i b t|) :
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q sL) i ≤
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q sH) i ∧
    ∀ j, j ≠ i →
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q sH) j ≤
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q sL) j := by
  exact matched_target_advantage I admitted u q sL sH i hu hq hx hW hr hv hi

end
end MindFormal.CompanionAttention
