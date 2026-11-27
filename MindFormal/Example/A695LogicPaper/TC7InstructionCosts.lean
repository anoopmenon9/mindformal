import MindFormal.Example.A695LogicPaper.TC7Instruction

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped BigOperators

/-- The finite shared residue costs order one after transform scaling.
Its large raw magnitude is retained in every instruction write budget. -/
theorem scaled_residue_bound {ε : ℝ} (hε : ε∈Ioc (0 : ℝ) (1/100)) :
    ε*residueBound ε ≤ 6 := by
  have hnode (i : Fin 6) : ε*
      |tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives i| ≤ 1 := by
    have hid : ε*tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives i=
        (tc7Levels i+1/100)*(25/13)-ε*(examinationDrives i+
          ∑ j,equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) j*
            tc7Levels j) := by
      unfold tc7ResidueLevels
      norm_num [tc7Levels,Fin.sum_univ_succ]
      field_simp [ne_of_gt hε.1]
      ring
    have hc : |ε*tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives i| ≤ 1 := by
      rw [hid]
      fin_cases i <;> norm_num [tc7Levels,examinationDrives,focusDrive,
        equilibriumRow,squareMass,Fin.sum_univ_succ]
      all_goals rw [abs_le]
      all_goals constructor <;> nlinarith [hε.1,hε.2]
    simpa only [abs_mul,abs_of_pos hε.1] using hc
  unfold residueBound
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin 6,(1 : ℝ) := Finset.sum_le_sum (fun i _ ↦ hnode i)
    _ = _ := by norm_num

/-- Even the instruction receiver's full coefficient enclosure has a
small scaled pool cost. No large raw instruction or auxiliary column is
discarded from this estimate. -/
theorem scaled_instruction_row_cost {ε : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) :
    ε*(instructionRowCap ε+2) ≤ 1/10000 ∧
      (instructionRowCap ε+2)*(ε*cueGain 0) ≤ 1/250 := by
  have hr := scaled_residue_bound ⟨hε.1,by linarith [hε.2]⟩
  have hscaled : ε*(instructionRowCap ε+2) ≤ 1/10000 := by
    unfold instructionRowCap instructionLoad quenchMatrixCap
    norm_num [writeGain,focusDrive]
    nlinarith [hε.2]
  refine ⟨hscaled,?_⟩
  have hgain : cueGain 0 ≤ 4 := (le_abs_self _).trans (cue_gain_bound 0)
  have hnonneg : 0 ≤ ε*(instructionRowCap ε+2) := by
    apply mul_nonneg hε.1.le
    unfold instructionRowCap
    have h : 0 ≤ quenchMatrixCap (writeGain : ℝ) 2 (1/1000)
        (instructionLoad ε+(focusDrive : ℝ)) :=
      quenchMatrixCap_nonneg (by norm_num [writeGain]) (by norm_num)
      (by norm_num) (add_nonneg (instruction_load_nonneg ε)
        (by norm_num [focusDrive]))
    linarith
  have h := mul_le_mul_of_nonneg_left hgain hnonneg
  nlinarith

end
end MindFormal.A695LogicPaper.TC7
