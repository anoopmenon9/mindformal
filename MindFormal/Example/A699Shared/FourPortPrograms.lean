import MindFormal.Example.A699Shared.FourPortCarry
set_option linter.style.header false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open AstraCarried
open scoped BigOperators

def carriedProgram (t : ℝ) (ht : 0 ≤ t) : BlockProgram 10 where
  length := 6
  level := fun k ↦ if k < 4 then fineLevel k else coarseLevel (k-4)
  duration := fun k ↦ if k < 4 then fineDose else t
  nonnegative := fun k i ↦ by
    split_ifs <;> exact groupActivity_nonnegative _ i
  durations_nonnegative := fun k ↦ by
    split_ifs
    · exact fineDose_pos.le
    · exact ht
  nonempty := fun k _ ↦ by
    split_ifs
    · unfold fineLevel
      rw [groupActivity_square_sum, fineGroup_card]
      norm_num
    · unfold coarseLevel
      rw [groupActivity_square_sum, coarseGroup_card]
      norm_num
  budget := fun i ↦ by
    fin_cases i <;>
      norm_num [fineLevel, coarseLevel, groupActivity, fineGroup, coarseGroup,
        feature, fine, Fin.sum_univ_succ]

theorem carried_program_prefix (P : Parameters) (t : ℝ) (ht : 0 ≤ t)
    (k : ℕ) (hk : k ≤ 4) :
    blockBank (P.withGain 1 (by norm_num)) (carriedProgram t ht).level
      (carriedProgram t ht).duration 0 k = finePrefix k := by
  rw [← fine_bank_prefix P k hk]
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk4 : k < 4 := by omega
    simp only [blockBank, ih (by omega)]
    simp only [carriedProgram, hk4, ite_true]

/-- The later coarse bank is reached by six consecutive finite writer
blocks of one program from zero. The earlier four fine formations are
carried into both coarse blocks without resetting the state. -/
theorem carried_program_bank (P : Parameters) (t : ℝ) (ht : 0 ≤ t) :
    blockBank (P.withGain 1 (by norm_num)) (carriedProgram t ht).level
      (carriedProgram t ht).duration 0 (carriedProgram t ht).length = coarseAfterFine P t := by
  change heldBank (P.withGain 1 (by norm_num)) (groupActivity (coarseGroup 1))
    (heldBank (P.withGain 1 (by norm_num)) (groupActivity (coarseGroup 0))
      (blockBank (P.withGain 1 (by norm_num)) (carriedProgram t ht).level
        (carriedProgram t ht).duration 0 4) t) t = _
  rw [carried_program_prefix P t ht 4 le_rfl]
  rfl

end
end MindFormal.A699Shared.FourPort
