import MindFormal.Example.A695GamesRoles.PartnerTargets
import MindFormal.Example.A695GamesRoles.LearnerControls

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set RetainedCalendar
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def phaseTime (epsilon : ℝ) (k : Fin 10) : ℝ :=
  freeTime epsilon (k.val/3)+2*(k.val%3:ℕ)

def phaseKind (k : Fin 10) : Fin 4 := if k.val%3=0 then 1 else if k.val%3=1 then 2 else 3

theorem phaseTime_nonnegative {epsilon : ℝ} (he : 0 < epsilon) (k : Fin 10) :
    0 ≤ phaseTime epsilon k := by
  have hp := period_gt he
  have hp0 : 0 ≤ period epsilon := by linarith
  unfold phaseTime freeTime
  positivity

theorem phaseTime_separated {epsilon : ℝ} (he : 0 < epsilon) (j k : Fin 10) (hjk : j < k) :
    phaseTime epsilon j+2 ≤ phaseTime epsilon k := by
  have hp := period_gt he
  fin_cases j <;> fin_cases k <;> norm_num [phaseTime,freeTime] at * <;> linarith

theorem phaseTime_mono {epsilon : ℝ} (he : 0 < epsilon) {j k : Fin 10} (hjk : j ≤ k) :
    phaseTime epsilon j ≤ phaseTime epsilon k := by
  rcases lt_or_eq_of_le hjk with hjk | rfl
  · linarith [phaseTime_separated he j k hjk]
  · exact le_rfl

theorem phaseOffer_sum (epsilon t : ℝ) (i : Fin 7) :
    offers epsilon t 1 i=∑ k : Fin 10,
      gate (Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon)) t*partnerOffer (phaseKind k) i := by
  fin_cases i <;> norm_num [offers,phaseTime,phaseKind,partnerOffer,offered,freeTime,Fin.sum_univ_succ] <;> ring

/-- Only the literal offered interval is active. All ten potential own
commitments, including the last free query, are accounted for. -/
theorem offers_on_phase {epsilon : ℝ} (he : epsilon ∈ Ioc (0 : ℝ) (1/2))
    (k : Fin 10) {t : ℝ} (ht : t ∈ Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon)) :
    offers epsilon t 1=partnerOffer (phaseKind k) := by
  funext i
  rw [phaseOffer_sum,Finset.sum_eq_single k]
  · simp [gate,ht]
  · intro j _ hne
    have hn : t ∉ Icc (phaseTime epsilon j) (phaseTime epsilon j+epsilon) := by
      intro hj
      rcases lt_or_gt_of_ne hne with hjk | hkj
      · linarith [phaseTime_separated he.1 j k hjk,he.2,ht.1,hj.2]
      · linarith [phaseTime_separated he.1 k j hkj,he.2,ht.2,hj.1]
    simp [gate,hn]
  · simp

/-- An input gap is derived from the previous and next offered intervals;
no native commitment or desired response is used to switch these offers. -/
theorem offers_off_gap {epsilon : ℝ} (he : 0 < epsilon) (k : Fin 10) (hk : 0 < k.val)
    {t : ℝ}
    (hl : phaseTime epsilon ⟨k.val-1,by omega⟩+epsilon < t)
    (hr : t < phaseTime epsilon k) : offers epsilon t 1=partnerOffer 0 := by
  funext i
  rw [phaseOffer_sum]
  have heq : ∀ j : Fin 10,t ∉ Icc (phaseTime epsilon j) (phaseTime epsilon j+epsilon) := by
    intro j hj
    by_cases hjk : j.val < k.val
    · have hjp : j ≤ (⟨k.val-1,by omega⟩:Fin 10) := by change j.val ≤ k.val-1; omega
      linarith [phaseTime_mono he hjp,hj.2]
    · have hkj : k ≤ j := by change k.val ≤ j.val; omega
      linarith [phaseTime_mono he hkj,hj.1]
  simp [gate,heq,partnerOffer]

end
end MindFormal.A695GamesRoles.Learner
