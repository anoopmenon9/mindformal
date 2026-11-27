/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A699Shared.FourPortBattery
import MindFormal.Example.A718AcquiredConcepts.FineCarry

/-! Source coordinates and the complete intermediate-dose normalization pool. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open Set AstraCarried A699Shared FourPort
open scoped BigOperators

def IntermediateDoseFormula : Prop :=
    ownFeatureCoefficient 3 = 3 / 16 + (1 / 30 - 3 / 16) * Real.exp (-(72 / 125 : ℝ)) +
      (1 / 15) * Real.exp (-(27 / 50 : ℝ)) ∧
    siblingFeatureCoefficient 3 = 3 / 16 + (1 / 30 - 3 / 16) * Real.exp (-(72 / 125 : ℝ)) -
      (1 / 30) * Real.exp (-(27 / 50 : ℝ)) ∧
    parentCoefficient 3 = (3 / 16) * (1 - Real.exp (-(72 / 125 : ℝ))) ∧
    ownFineCoefficient 3 = (1 / 30) * (2 + Real.exp (-(9 / 250 : ℝ))) ∧
    siblingFineCoefficient 3 < 0

theorem intermediate_coefficient_values : IntermediateDoseFormula := by
  refine ⟨?_, ?_, ?_, ?_, intermediate_coefficients.2.2.2.2.2.2⟩
  all_goals norm_num [ownFeatureCoefficient, siblingFeatureCoefficient, parentCoefficient,
    ownFineCoefficient, bindingDecay, activeDecay, inactiveDecay]

theorem intermediate_positive :
    0 < ownFeatureCoefficient 3 ∧ 0 < siblingFeatureCoefficient 3 ∧
    0 < parentCoefficient 3 ∧ 0 < ownFineCoefficient 3 := by
  have hr0 := Real.exp_pos (-(27 / 50 : ℝ))
  have hr1 := Real.exp_lt_one_iff.mpr (by norm_num : -(27 / 50 : ℝ) < 0)
  have hk0 := Real.exp_pos (-(72 / 125 : ℝ))
  have hk1 := Real.exp_lt_one_iff.mpr (by norm_num : -(72 / 125 : ℝ) < 0)
  obtain ⟨ha, hb, hc, hd, _⟩ := intermediate_coefficient_values
  refine ⟨?_, ?_, by linarith [intermediate_coefficients.2.2.1],
    by linarith [intermediate_coefficients.2.2.2.2.1]⟩
  · rw [ha]
    linarith
  · rw [hb]
    linarith

theorem intermediate_entire_pool (P : Parameters) :
    pool (17 / 1000) (cueInput (coarseAfterFine P 3) 0) =
      17 / 1000 + 1 / 20 + (ownFeatureCoefficient 3 + siblingFeatureCoefficient 3 +
        parentCoefficient 3 + ownFineCoefficient 3) * (1 / 5) := by
  obtain ⟨ha, hb, hc, hd⟩ := intermediate_positive
  have he := intermediate_coefficients.2.2.2.2.2.2
  have hown : 0 ≤ (1 / 20 : ℝ) + ownFeatureCoefficient 3 * (1 / 5) := by positivity
  have hsib : 0 ≤ siblingFeatureCoefficient 3 * (1 / 5) := by positivity
  have hparent : 0 ≤ parentCoefficient 3 * (1 / 5) := by positivity
  have hfine : 0 ≤ ownFineCoefficient 3 * (1 / 5) := by positivity
  have hwrong : siblingFineCoefficient 3 * (1 / 5) ≤ 0 := by linarith
  simp only [pool, Fin.sum_univ_succ, cueInput_eq, coarseAfterFine_column]
  norm_num [carriedColumn, readInput, cueActivity, feature, fine, parent, sibling,
    max_eq_left hown, max_eq_left hsib, max_eq_left hparent, max_eq_left hfine,
    max_eq_right hwrong]
  ring

/-- Full-pool shares at dose three, with every receiver, sigma and world
input retained. The wrong old fine row is negative in the complete writer. -/
theorem intermediate_shares (P : Parameters) (j : Fin 4) :
    1 / 10 < cueInput (coarseAfterFine P 3) j (fine j) /
      pool (17 / 1000) (cueInput (coarseAfterFine P 3) j) ∧
    1 / 10 < cueInput (coarseAfterFine P 3) j (parent j) /
      pool (17 / 1000) (cueInput (coarseAfterFine P 3) j) ∧
    coarseAfterFine P 3 (fine (sibling j), feature j) < 0 := by
  obtain ⟨hf, hc, _⟩ := intermediate_pool_margins P j
  change 0 < cueInput (coarseAfterFine P 3) j (fine j) /
    pool (17 / 1000) (cueInput (coarseAfterFine P 3) j) - 1 / 10 at hf
  change 0 < cueInput (coarseAfterFine P 3) j (parent j) /
    pool (17 / 1000) (cueInput (coarseAfterFine P 3) j) - 1 / 10 at hc
  refine ⟨by linarith, by linarith, ?_⟩
  rw [coarseAfterFine_column]
  have he : carriedColumn 3 j (fine (sibling j)) = siblingFineCoefficient 3 := by
    fin_cases j <;> norm_num [carriedColumn, feature, fine, parent, sibling]
  rw [he]
  exact intermediate_coefficients.2.2.2.2.2.2

def FourPortGeometry (P : Parameters) (t : ℝ) (ht : 0 ≤ t) : Prop :=
  IntermediateDoseFormula ∧
  (∀ U j, physicalInput U (j : Fin 4) = cueActivity {feature j} U) ∧
  (∀ U z (i : Fin 10), 4 ≤ (i : ℕ) → physicalInput U z i = 0) ∧
  |(1 : ℝ) - 2| = 1 ∧ |(0 : ℝ) - 1| = 1 ∧
  (∀ k, blockBank (P.withGain 1 (by norm_num)) (programs t ht k).level
    (programs t ht k).duration 0 (programs t ht k).length = banks P t k) ∧
  (∀ j, heldSurplus fineBank (readInput j) (cue j) (fine j) = 20 / 107 - 1 / 10 ∧
    heldSurplus coarseBank (readInput j) (cue j) (parent j) = 20 / 127 - 1 / 10) ∧
  pool (17 / 1000) (cueInput (coarseAfterFine P 3) 0) =
    17 / 1000 + 1 / 20 + (ownFeatureCoefficient 3 + siblingFeatureCoefficient 3 +
      parentCoefficient 3 + ownFineCoefficient 3) * (1 / 5) ∧
  (∀ j, 1 / 10 < cueInput (coarseAfterFine P 3) j (fine j) /
      pool (17 / 1000) (cueInput (coarseAfterFine P 3) j) ∧
    1 / 10 < cueInput (coarseAfterFine P 3) j (parent j) /
      pool (17 / 1000) (cueInput (coarseAfterFine P 3) j) ∧
    coarseAfterFine P 3 (fine (sibling j), feature j) < 0) ∧
  (∀ j, heldSurplus longBank (readInput j) (cue j) (fine j) = 80 / 1157 - 1 / 10 ∧
    heldSurplus longBank (readInput j) (cue j) (parent j) = 225 / 1157 - 1 / 10) ∧
  (∀ s : ℝ, 0 ≤ s →
    coarseAfterFine P s (4, 0) = (1 / 30) * (2 + inactiveDecay s) ∧
    coarseAfterFine P s (4, 1) = (1 / 30) * (-1 + inactiveDecay s) ∧
    coarseAfterFine P s (4, 8) = (1 / 30) * (-1 + inactiveDecay s)) ∧
  pool (17 / 1000) (cueInput longBank 0) = (1157 / 6000 : ℝ) ∧
  cueInput longBank 0 (fine 0) = (1 / 75 : ℝ) ∧
  cueInput longBank 0 (parent 0) = (3 / 80 : ℝ) ∧
  Filter.Tendsto (coarseAfterFine P) Filter.atTop (nhds longBank)

theorem four_port_geometry (P : Parameters) (t : ℝ) (ht : 0 ≤ t) :
    FourPortGeometry P t ht := by
  refine ⟨intermediate_coefficient_values, physicalInput_integer, ?_, by norm_num, by norm_num,
    program_banks P t ht,
    fun j ↦ ⟨(calibrated_pool_margins j).1, (calibrated_pool_margins j).2.1⟩,
    intermediate_entire_pool P, intermediate_shares P,
    fun j ↦ ⟨(long_pool_margins j).1, (long_pool_margins j).2.1⟩,
    fun s _ ↦ old_fine_row P s, long_entire_pool.1, long_fine_input, long_entire_pool.2,
    coarseAfterFine_limit P⟩
  intro U z i hi
  simp only [physicalInput, show ¬ (i : ℕ) < 4 by omega, dite_false]

end
end MindFormal.A718AcquiredConcepts
