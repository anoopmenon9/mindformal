import MindFormal.Example.A699Shared.FourPortGroups
import MindFormal.Example.AstraCarried.BlockLimits
set_option linter.style.header false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open AstraCarried
open scoped BigOperators

def finePrefix (k : ℕ) : RelationBank 10 :=
  ∑ j ∈ Finset.range k, groupBank (fineGroup ⟨j % 4, Nat.mod_lt _ (by omega)⟩) (1/10)

/-- Every fine relation comes from its full finite writer block, starting
at zero. All old rows and cross entries are carried through every block. -/
theorem fine_bank_prefix (P : Parameters) (k : ℕ) (hk : k ≤ 4) :
    blockBank (P.withGain 1 (by norm_num)) fineLevel (fun _ ↦ fineDose) 0 k = finePrefix k := by
  induction k with
  | zero => simp [blockBank, finePrefix]
  | succ k ih =>
    have hk4 : k < 4 := by omega
    let S := fineGroup ⟨k % 4, Nat.mod_lt _ (by omega)⟩
    have hd (l : ℕ) (hl : l ∈ Finset.range k) :
        Disjoint (fineGroup ⟨l % 4, Nat.mod_lt _ (by omega)⟩) S := by
      apply fineGroup_disjoint
      intro he
      have hv := congrArg Fin.val he
      dsimp at hv
      rw [Nat.mod_eq_of_lt hk4, Nat.mod_eq_of_lt (by
        have := Finset.mem_range.mp hl
        omega : l < 4)] at hv
      have := Finset.mem_range.mp hl
      omega
    have hrow (i : Fin 10) (hi : i ∈ S) (j : Fin 10) : finePrefix k (i,j) = 0 := by
      simp only [finePrefix, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro l hl
      have hn : i ∉ fineGroup ⟨l % 4, Nat.mod_lt _ (by omega)⟩ :=
        fun hs ↦ Finset.disjoint_left.mp (hd l hl) hs hi
      simp [groupBank, hn]
    have hcol (i j : Fin 10) (hj : j ∈ S) : finePrefix k (i,j) = 0 := by
      simp only [finePrefix, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro l hl
      have hn : j ∉ fineGroup ⟨l % 4, Nat.mod_lt _ (by omega)⟩ :=
        fun hs ↦ Finset.disjoint_left.mp (hd l hl) hs hj
      simp [groupBank, hn]
    rw [blockBank, ih (by omega)]
    change heldBank (P.withGain 1 (by norm_num)) (groupActivity S) (finePrefix k) fineDose = _
    rw [heldBank_group_disjoint P S (finePrefix k) fineDose hrow hcol]
    change finePrefix k + groupBank S (groupWeight (fineGroup _) fineDose) = _
    rw [fineWeight]
    simp only [finePrefix, Finset.sum_range_succ, S]

def fineBank : RelationBank 10 := finePrefix 4

theorem fine_program_bank (P : Parameters) :
    blockBank (P.withGain 1 (by norm_num)) fineProgram.level fineProgram.duration 0
      fineProgram.length = fineBank := fine_bank_prefix P 4 le_rfl

/-- Both coarse groups are acquired from the plain bank at any finite
dose. This is the full 10-by-10 bank, including all zero cross entries. -/
theorem coarse_program_bank (P : Parameters) (t : ℝ) (ht : 0 ≤ t) :
    blockBank (P.withGain 1 (by norm_num)) (coarseProgram t ht).level
      (coarseProgram t ht).duration 0 (coarseProgram t ht).length =
      groupBank (coarseGroup 0) (groupWeight (coarseGroup 0) t) +
        groupBank (coarseGroup 1) (groupWeight (coarseGroup 1) t) := by
  change heldBank (P.withGain 1 (by norm_num)) (groupActivity (coarseGroup 1))
    (heldBank (P.withGain 1 (by norm_num)) (groupActivity (coarseGroup 0)) 0 t) t = _
  rw [heldBank_group_zero]
  exact heldBank_disjoint_groups P _ _ _ _ coarseGroup_disjoint

theorem coarse_calibrated_bank (P : Parameters) :
    blockBank (P.withGain 1 (by norm_num)) (coarseProgram coarseDose coarseDose_pos.le).level
      (coarseProgram coarseDose coarseDose_pos.le).duration 0
      (coarseProgram coarseDose coarseDose_pos.le).length =
      groupBank (coarseGroup 0) (1/10) + groupBank (coarseGroup 1) (1/10) := by
  rw [coarse_program_bank, coarseWeight, coarseWeight]

end
end MindFormal.A699Shared.FourPort
