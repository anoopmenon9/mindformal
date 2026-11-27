import MindFormal.Example.A699Shared.FourPortPools
import MindFormal.Tools.A699Shared.IntermediateDecay
set_option linter.style.header false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open AstraCarried
open scoped BigOperators

theorem intermediate_coefficients :
    ownFeatureCoefficient 3 < 3/20 ∧ siblingFeatureCoefficient 3 < 9/100 ∧
    2/25 < parentCoefficient 3 ∧ parentCoefficient 3 < 9/100 ∧
    19/200 < ownFineCoefficient 3 ∧ ownFineCoefficient 3 < 1/10 ∧
    siblingFineCoefficient 3 < 0 := by
  obtain ⟨hr₁,hr₂,hk₁,hk₂,hs₁,hs₂⟩ := intermediate_decay_bounds
  norm_num [ownFeatureCoefficient, siblingFeatureCoefficient, parentCoefficient,
    ownFineCoefficient, siblingFineCoefficient, bindingDecay, activeDecay, inactiveDecay]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def cueInput (W : RelationBank 10) (j : Fin 4) (i : Fin 10) : ℝ :=
  max (readInput j i + ∑ k, W (i,k)*cue j k) 0

theorem cueInput_eq (W : RelationBank 10) (j : Fin 4) (i : Fin 10) :
    cueInput W j i = max (readInput j i + W (i,feature j)*(1/5)) 0 := by
  simp [cueInput, cue, cueActivity, mul_ite]

def intermediateUpper (j : Fin 4) (i : Fin 10) : ℝ :=
  if i = feature j then 2/25 else
  if i = feature (sibling j) then 9/500 else
  if i = parent j then 9/500 else
  if i = fine j then 1/50 else 0

/-- A rational enclosure of the entire intermediate pool. The negative
old fine row contributes zero after ReLU, rather than being discarded from
the writer. The upper bound retains all ten possible receivers. -/
theorem intermediate_inputs (P : Parameters) (j : Fin 4) :
    (2/125 : ℝ) < cueInput (coarseAfterFine P 3) j (parent j) ∧
    (19/1000 : ℝ) < cueInput (coarseAfterFine P 3) j (fine j) ∧
    pool (17/1000) (cueInput (coarseAfterFine P 3) j) ≤ 153/1000 ∧
    (∀ i ∈ labels, i ≠ fine j → i ≠ parent j → cueInput (coarseAfterFine P 3) j i = 0) := by
  obtain ⟨ha,hb,hc₁,hc₂,hd₁,hd₂,he⟩ := intermediate_coefficients
  have hu (i : Fin 10) : cueInput (coarseAfterFine P 3) j i ≤ intermediateUpper j i := by
    rw [cueInput_eq, coarseAfterFine_column]
    fin_cases j <;> fin_cases i <;>
      norm_num [readInput, cueActivity, carriedColumn, intermediateUpper,
        feature, fine, parent, sibling, max_le_iff] <;> linarith
  have hsum : (∑ i, intermediateUpper j i) = (136/1000 : ℝ) := by
    fin_cases j <;>
      norm_num [intermediateUpper, feature, fine, parent, sibling, Fin.sum_univ_succ]
  refine ⟨?_,?_,?_,?_⟩
  · have hl : parentCoefficient 3*(1/5) ≤ cueInput (coarseAfterFine P 3) j (parent j) := by
      rw [cueInput_eq, coarseAfterFine_column]
      fin_cases j <;> simp [readInput, cueActivity, carriedColumn, feature, parent, sibling]
    linarith
  · have hl : ownFineCoefficient 3*(1/5) ≤ cueInput (coarseAfterFine P 3) j (fine j) := by
      rw [cueInput_eq, coarseAfterFine_column]
      fin_cases j <;> simp [readInput, cueActivity, carriedColumn, feature, fine, parent, sibling]
    linarith
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hu i)
    rw [hsum] at hh
    dsimp [pool]
    linarith
  · intro i hi hf hp
    rw [cueInput_eq, coarseAfterFine_column]
    fin_cases j <;> fin_cases i <;>
      norm_num [readInput, cueActivity, carriedColumn, feature, fine, parent,
        sibling, labels] at * <;> linarith

/-- At the finite dose mt=3 both native levels have positive full-pool
targets while every wrong tested label is strictly suppressed. This is the
shared input to the separate fine/coarse native-level read certificates. -/
theorem intermediate_pool_margins (P : Parameters) (j : Fin 4) :
    0 < heldSurplus (coarseAfterFine P 3) (readInput j) (cue j) (fine j) ∧
    0 < heldSurplus (coarseAfterFine P 3) (readInput j) (cue j) (parent j) ∧
    ∀ i ∈ labels, i ≠ fine j → i ≠ parent j →
      heldSurplus (coarseAfterFine P 3) (readInput j) (cue j) i = -1/10 := by
  obtain ⟨hc, hf, hpool, hzero⟩ := intermediate_inputs P j
  have hp : 0 < pool (17/1000) (cueInput (coarseAfterFine P 3) j) :=
    pool_pos _ _ (by norm_num) (fun _ ↦ le_max_right _ _)
  have he (i : Fin 10) : heldSurplus (coarseAfterFine P 3) (readInput j) (cue j) i =
      cueInput (coarseAfterFine P 3) j i /
        pool (17/1000) (cueInput (coarseAfterFine P 3) j) - 1/10 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [he]
    apply sub_pos.mpr
    apply (lt_div_iff₀ hp).mpr
    linarith
  · rw [he]
    apply sub_pos.mpr
    apply (lt_div_iff₀ hp).mpr
    linarith
  · intro i hi hfi hpi
    rw [he, hzero i hi hfi hpi, zero_div, zero_sub]
    ring

end
end MindFormal.A699Shared.FourPort
