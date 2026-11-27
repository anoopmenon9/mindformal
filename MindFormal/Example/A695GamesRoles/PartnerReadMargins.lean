import MindFormal.Example.A695GamesRoles.PartnerActivity
import MindFormal.Example.A695GamesRoles.PartnerPrefix
import MindFormal.Example.A695GamesRoles.PolicyRivals

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set

theorem partner_below {K : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z : State)
    (hz : PhysicalMindState z) (i : Fin 7)
    (hx : mindActivity z i ≤ 1/50000)
    (hv : mindValue z i 0 ()-mindValue z i 1 () ≤ 3001/500) :
    (mind 1 K epsilon he).reads.guards false (physicalRetract z) i < 0 := by
  rw [action_guard _ _ _ _ _ hz]
  by_cases hi : i=0 ∨ i=1
  · simp only [hi,ite_true]
    norm_num
    linarith
  · simp [hi]

theorem partner_above {K : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z : State)
    (hz : PhysicalMindState z) (i : Fin 7) (hi : i=0 ∨ i=1)
    (hx : (48/100:ℝ) ≤ mindActivity z i)
    (hv : (-1/500:ℝ) ≤ mindValue z i 0 ()-mindValue z i 1 ()) :
    0 ≤ (mind 1 K epsilon he).reads.guards false (physicalRetract z) i := by
  rw [action_guard _ _ _ _ _ hz]
  simp only [hi,ite_true]
  norm_num
  linarith

theorem partner_free_dominance {K : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (arm : Bool) (z : State) (hz : PhysicalMindState z)
    (hx : |mindActivity z 0-mindActivity z 1| ≤ 1/40000)
    (hv : (49/100:ℝ) ≤ (if arm then 1 else -1)*
      ((mindValue z 0 0 ()-mindValue z 0 1 ())-
        (mindValue z 1 0 ()-mindValue z 1 1 ()))) :
    (mind 1 K epsilon he).reads.scores false (physicalRetract z) (policyRival arm) <
      (mind 1 K epsilon he).reads.scores false (physicalRetract z) (policyLabel arm) := by
  rw [action_score _ _ _ _ _ hz,action_score _ _ _ _ _ hz]
  have hb := abs_le.mp hx
  cases arm <;> norm_num [policyLabel,policyRival] at hv ⊢ <;> linarith [hb.1,hb.2]

end
end MindFormal.A695GamesRoles.Learner
