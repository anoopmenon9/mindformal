import MindFormal.Example.A699Shared.FourPortCarry
import MindFormal.Example.AstraCarried.ShortAperture
set_option linter.style.header false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open AstraCarried Filter Topology
open scoped BigOperators

def coarseBank : RelationBank 10 := groupBank (coarseGroup 0) (1/10) +
  groupBank (coarseGroup 1) (1/10)
def cue (j : Fin 4) : Fin 10 → ℝ := cueActivity {feature j} (1/5)
def readInput (j : Fin 4) : Fin 10 → ℝ := cueActivity {feature j} (1/20)
def labels : Finset (Fin 10) := {4,5,6,7,8,9}

set_option maxHeartbeats 800000 in
-- Forty receiver/view pairs evaluate the complete ten-input normalization.
/-- The fine and coarse entrance shares are evaluated with every
receiver and diagonal in the common normalization pool. -/
theorem calibrated_pool_margins (j : Fin 4) :
    heldSurplus fineBank (readInput j) (cue j) (fine j) = 20/107 - 1/10 ∧
    heldSurplus coarseBank (readInput j) (cue j) (parent j) = 20/127 - 1/10 ∧
    (∀ i ∈ labels, i ≠ fine j → heldSurplus fineBank (readInput j) (cue j) i = -1/10) ∧
    (∀ i ∈ labels, i ≠ parent j → heldSurplus coarseBank (readInput j) (cue j) i = -1/10) := by
  fin_cases j <;> refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | intro i hi hn
      fin_cases i <;>
        norm_num [heldSurplus, pool, fineBank, finePrefix, fineGroup, groupBank, coarseBank,
          coarseGroup, readInput, cue, cueActivity, feature, fine, parent, labels,
          Fin.sum_univ_succ, Finset.sum_range_succ] at *
    | norm_num [heldSurplus, pool, fineBank, finePrefix, fineGroup, groupBank, coarseBank,
        coarseGroup, readInput, cue, cueActivity, feature, fine, parent,
        Fin.sum_univ_succ, Finset.sum_range_succ]

def longBank : RelationBank 10 :=
  heldLimit (groupActivity (coarseGroup 1)) (heldLimit (groupActivity (coarseGroup 0)) fineBank)

theorem coarseAfterFine_limit (P : Parameters) :
    Tendsto (coarseAfterFine P) atTop (𝓝 longBank) := by
  apply heldBank_limit (P.withGain 1 (by norm_num)) _ (groupActivity_nonnegative _)
    (by rw [groupActivity_square_sum, coarseGroup_card]; norm_num)
  exact heldBank_limit (P.withGain 1 (by norm_num)) _ (groupActivity_nonnegative _)
    (by rw [groupActivity_square_sum, coarseGroup_card]; norm_num) tendsto_const_nhds

set_option maxHeartbeats 2000000 in
-- The two complete limiting writer maps are evaluated on all four cues.
/-- The retained fine input falls below the gain share only after its
signed prediction writes and every positive competitor enter the pool. -/
theorem long_pool_margins (j : Fin 4) :
    heldSurplus longBank (readInput j) (cue j) (fine j) = 80/1157 - 1/10 ∧
    heldSurplus longBank (readInput j) (cue j) (parent j) = 225/1157 - 1/10 ∧
    (∀ i ∈ labels, i ≠ fine j → i ≠ parent j →
      heldSurplus longBank (readInput j) (cue j) i = -1/10) := by
  fin_cases j <;> refine ⟨?_, ?_, ?_⟩
  all_goals
    first
    | intro i hi hf hp
      fin_cases i <;>
        norm_num [heldSurplus, pool, longBank, heldLimit, groupActivity, fineBank, finePrefix,
          fineGroup, groupBank, coarseGroup, readInput, cue, cueActivity, feature, fine, parent,
          labels, Fin.sum_univ_succ, Finset.sum_range_succ] at *
    | norm_num [heldSurplus, pool, longBank, heldLimit, groupActivity, fineBank, finePrefix,
        fineGroup, groupBank, coarseGroup, readInput, cue, cueActivity, feature, fine, parent,
        Fin.sum_univ_succ, Finset.sum_range_succ]

end
end MindFormal.A699Shared.FourPort
