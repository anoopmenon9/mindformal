import MindFormal.Tools.A695LogicPaper.RationalScore
import MindFormal.Tools.A695LogicPaper.OptimizerFold

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
open scoped BigOperators
open IntegerProgram

variable {m n : ℕ}

def pack (pay : Fin (m+1) → Fin (n+1) → ℕ) (u : Fin (m+1) → ℕ) :
    Fin (m+2) → ℕ := Fin.cons (tableScore pay u) u

theorem packed_trial (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (Q : ℕ) (old trial : Fin (m+1) → ℕ) (ho : ∑ i,old i=Q) :
    trialChoice (encodedTable pay) Q (pack (encodedTable pay) old) trial=
      pack (encodedTable pay) (keepBetter pay Q old trial) := by
  by_cases ht : (∑ i,trial i)=Q
  · have he := encoded_minimum_lt pay Q old trial ho ht
    unfold trialChoice keepBetter pack
    simp only [Fin.cons_zero]
    by_cases hi : minimumColumn pay old< minimumColumn pay trial
    · rw [ite_eq_left ⟨ht,he.mpr hi⟩,ite_eq_left ⟨ht,hi⟩]
    · rw [ite_eq_right (by tauto :
        ¬ ((∑ i,trial i)=Q ∧ minimumColumn pay old< minimumColumn pay trial))]
      rw [ite_eq_right (by exact fun h ↦ hi (he.mp h.2))]
  · simp only [trialChoice,pack,Fin.cons_zero,keepBetter,ht,false_and,ite_false]

theorem packed_fold (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (Q : ℕ) (xs : List (Fin (m+1) → ℕ)) (old : Fin (m+1) → ℕ)
    (ho : ∑ i,old i=Q) :
    xs.foldl (trialChoice (encodedTable pay) Q) (pack (encodedTable pay) old)=
      pack (encodedTable pay) (xs.foldl (keepBetter pay Q) old) := by
  induction xs generalizing old with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,packed_trial pay Q old x ho]
    exact ih _ (keepBetter_admissible pay Q old x ho)

/-- The native packed fold computes precisely the optimizer verified on the
calibrated rational table, with the same strict tie rule. -/
theorem packed_optimizer (pay : Fin (m+1) → Fin (n+1) → ℚ) (Q : ℕ) :
    (counterTuples Q (m+1)).foldl (trialChoice (encodedTable pay) Q)
      (pack (encodedTable pay) (firstCounts m Q))=
        pack (encodedTable pay) (optimize pay Q) :=
  packed_fold pay Q _ _ (firstCounts_sum m Q)

end MindFormal.A695LogicPaper.SecurityProgram
