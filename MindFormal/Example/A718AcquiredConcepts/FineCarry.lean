/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A699Shared.FourPortIntermediate

/-! The entire old fine row survives later full mixed writing, with signed losses. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open AstraCarried A699Shared FourPort
open scoped BigOperators

theorem old_fine_row (P : Parameters) (t : ℝ) :
    coarseAfterFine P t (4, 0) = (1 / 30) * (2 + inactiveDecay t) ∧
    coarseAfterFine P t (4, 1) = (1 / 30) * (-1 + inactiveDecay t) ∧
    coarseAfterFine P t (4, 8) = (1 / 30) * (-1 + inactiveDecay t) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [carriedColumn, feature, fine, parent, sibling, ownFineCoefficient] using
      coarseAfterFine_column P t 0 4
  · simpa [carriedColumn, feature, fine, parent, sibling, siblingFineCoefficient] using
      coarseAfterFine_column P t 1 4
  · norm_num [coarseAfterFine, heldBank, coholdRow, Parameters.withGain,
      groupActivity, coarseGroup, fineBank, finePrefix, fineGroup, groupBank,
      feature, fine, parent, Fin.sum_univ_succ, Finset.sum_range_succ, inactiveDecay]
    ring

theorem long_fine_input : cueInput longBank 0 (fine 0) = (1 / 75 : ℝ) := by
  norm_num [cueInput_eq, readInput, cueActivity, longBank, heldLimit, groupActivity,
    coarseGroup, fineBank, finePrefix, fineGroup, groupBank, feature, fine,
    Fin.sum_univ_succ, Finset.sum_range_succ]

theorem long_entire_pool :
    pool (17 / 1000) (cueInput longBank 0) = (1157 / 6000 : ℝ) ∧
    cueInput longBank 0 (parent 0) = (3 / 80 : ℝ) := by
  have hp : 0 < pool (17 / 1000) (cueInput longBank 0) :=
    pool_pos _ _ (by norm_num) (fun _ ↦ le_max_right _ _)
  have hf := (long_pool_margins 0).1
  change cueInput longBank 0 (fine 0) / pool (17 / 1000) (cueInput longBank 0) - 1 / 10 =
    80 / 1157 - 1 / 10 at hf
  rw [long_fine_input] at hf
  have he : (1 / 75 : ℝ) = (80 / 1157 : ℝ) * pool (17 / 1000) (cueInput longBank 0) :=
    (div_eq_iff hp.ne').mp (by linarith : (1 / 75 : ℝ) /
      pool (17 / 1000) (cueInput longBank 0) = 80 / 1157)
  have hpool : pool (17 / 1000) (cueInput longBank 0) = (1157 / 6000 : ℝ) := by linarith
  refine ⟨hpool, ?_⟩
  have hc := (long_pool_margins 0).2.1
  change cueInput longBank 0 (parent 0) / pool (17 / 1000) (cueInput longBank 0) - 1 / 10 =
    225 / 1157 - 1 / 10 at hc
  rw [hpool] at hc
  linarith

end
end MindFormal.A718AcquiredConcepts
