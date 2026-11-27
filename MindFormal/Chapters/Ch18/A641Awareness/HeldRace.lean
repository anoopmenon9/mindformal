import MindTag
import MindFormal.Run.A641Awareness.HeldRace

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section

/-- MC1.11 is a held-target, held-value comparison. P: finitely many
options with a common physical release, fixed target and entering activity.
H: their fixed read requirements calibrate the supplied held score at every
nonnegative elapsed time. C: the printed three-branch time, no arrival for
an empty requirement, and the released first-event comparison, retaining
the maximum-score and label tie rules even at an already-qualified release.
Transmission and the receiver's next race use their own entering data;
this theorem does not assert a plateau for an all-moving native history. -/
@[clause "21.11" 26]
theorem result_21_11_26_L645 {N : ℕ} {ν : ℝ} (hν : 0 < ν)
    (target start : Fin N → ℝ) (need : Fin N → Option ℝ)
    (score : Fin N → ℝ → ℝ) (bar release : ℝ)
    (hcal : ∀ j s,0 ≤ s → (bar ≤ score j s ↔
      ∃ b,need j=some b ∧ b ≤ referenceActivity ν (target j) (start j) s)) :
    (∀ j,optionalPassageTime ν (target j) (start j) (need j)=
      (need j).elim ⊤ (fun b ↦ if b ≤ start j then 0 else
        if b < target j then ↑(ν⁻¹*Real.log ((target j-start j)/(target j-b))) else ⊤)) ∧
    (∀ t i,ReleasedScoreFirstAt score bar release t i ↔
      0 ≤ t-release ∧
      optionalPassageTime ν (target i) (start i) (need i)=((t-release) : WithTop ℝ) ∧
      (∀ j,((t-release) : WithTop ℝ) ≤
        optionalPassageTime ν (target j) (start j) (need j)) ∧
      (∀ j,score j (t-release) ≤ score i (t-release)) ∧
      (∀ j,score j (t-release)=score i (t-release) → i ≤ j)) ∧
    (∀ i,ReleasedScoreFirstAt score bar release release i ↔
      InitialScoreWinner (fun j ↦ score j 0) bar i) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    cases h : need j with
    | none => rfl
    | some b => simp [optionalPassageTime,extendedPassageTime,passageTime,div_eq_mul_inv,mul_comm]
  · intro t i
    rw [released_score_iff]
    exact held_score_arrival_iff hν target start need score bar (t-release) i hcal
  · intro i
    rw [released_score_iff,sub_self,scoreFirstAt_zero_iff]

end
end MindFormal.A641Awareness
