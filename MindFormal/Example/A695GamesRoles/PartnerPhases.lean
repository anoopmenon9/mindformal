import MindFormal.Example.A695GamesRoles.PartnerCalendar
import MindFormal.Example.A695GamesRoles.PolicyRivals

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set RetainedCalendar

def phaseWinner (arm : Bool) (k : Fin 10) : Fin 7 :=
  if k.val%3=0 then (if k.val=0 then 1 else policyLabel arm)
  else if k.val%3=1 then 0 else 1

theorem phase_deadline {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/2)) (k : Fin 10) :
    phaseTime epsilon k+epsilon/2 ≤ horizon epsilon := by
  have hp := period_gt he.1
  fin_cases k <;> norm_num [phaseTime,freeTime,horizon] <;> linarith [he.2]

theorem phase_prefix {epsilon : ℝ} (he : epsilon ≤ 1/2) (k : Fin 10) :
    phaseTime epsilon k+epsilon/2 ≤ freeTime epsilon (k.val/3)+5 := by
  have hm : k.val%3 ≤ 2 := by omega
  have hm' : (k.val%3:ℕ) ≤ (2:ℝ) := by exact_mod_cast hm
  dsimp [phaseTime]
  linarith

theorem phase_large (arm : Bool) (k : Fin 10) :
    (49/100:ℝ) ≤ partnerTarget (phaseKind k) (phaseWinner arm k) := by
  fin_cases k <;> cases arm <;>
    norm_num [phaseKind,phaseWinner,policyLabel,partnerTarget,partnerOffer,Fin.sum_univ_succ]

theorem phase_free_late {epsilon : ℝ} (he : 0 < epsilon) (k : Fin 10)
    (hk : 0 < k.val) (hfree : k.val%3=0) : period epsilon ≤ phaseTime epsilon k := by
  have hp := period_gt he
  have hk' : (1:ℝ) ≤ (k.val/3:ℕ) := by exact_mod_cast (show 1 ≤ k.val/3 by omega)
  dsimp [phaseTime,freeTime]
  rw [hfree]
  norm_num
  nlinarith

end
end MindFormal.A695GamesRoles.Learner
