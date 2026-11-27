import MindFormal.Example.A695GamesRoles.FocalRaces

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set

/-- With the literal two-output mask, a qualifying competitor of the
policy action is its other output. The common member-specific bar then
makes a larger output score qualify as well. -/
theorem policy_rival {K : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (a : Fin 2) (arm : Bool) (z : State) (hz : PhysicalMindState z)
    (hscore : (mind a K epsilon he).reads.scores false (physicalRetract z) (policyRival arm) <
      (mind a K epsilon he).reads.scores false (physicalRetract z) (policyLabel arm))
    (j : Fin 7) (hne : j ≠ policyLabel arm)
    (hq : 0 ≤ (mind a K epsilon he).reads.guards false (physicalRetract z) j) :
    0 ≤ (mind a K epsilon he).reads.guards false (physicalRetract z) (policyLabel arm) ∧
      (mind a K epsilon he).reads.scores false (physicalRetract z) j <
        (mind a K epsilon he).reads.scores false (physicalRetract z) (policyLabel arm) := by
  have hj : j=policyRival arm := by
    rw [action_guard _ _ _ _ _ hz] at hq
    cases arm <;> fin_cases j <;> norm_num [policyLabel,policyRival] at *
  subst j
  constructor
  · rw [action_guard _ _ _ _ _ hz] at hq ⊢
    rw [action_score _ _ _ _ _ hz,action_score _ _ _ _ _ hz] at hscore
    cases arm <;> norm_num [policyLabel,policyRival] at hq hscore ⊢ <;> linarith
  · exact hscore

end
end MindFormal.A695GamesRoles.Learner
