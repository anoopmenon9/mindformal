import MindFormal.Example.A699Shared.FourPortMap
import MindFormal.Example.A699Shared.UniformBlocks
import MindFormal.Example.AstraCarried.FiniteBattery
set_option linter.style.header false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open AstraCarried
open scoped BigOperators

def fineGroup (j : Fin 4) : Finset (Fin 10) := {feature j, fine j}
def coarseGroup (b : Fin 2) : Finset (Fin 10) := if b = 0 then {0,1,8} else {2,3,9}

theorem fineGroup_card (j : Fin 4) : (fineGroup j).card = 2 := by
  fin_cases j <;> norm_num [fineGroup, feature, fine]

theorem coarseGroup_card (b : Fin 2) : (coarseGroup b).card = 3 := by
  fin_cases b <;> norm_num [coarseGroup]

theorem fineGroup_disjoint {j k : Fin 4} (h : j ≠ k) :
    Disjoint (fineGroup j) (fineGroup k) := by
  fin_cases j <;> fin_cases k <;> simp_all [fineGroup, feature, fine]

theorem coarseGroup_disjoint : Disjoint (coarseGroup 0) (coarseGroup 1) := by
  norm_num [coarseGroup]

def fineDose : ℝ := 250 / 47 * Real.log (90/43)
def coarseDose : ℝ := 125 / 24 * Real.log (15/7)

theorem fineDose_pos : 0 < fineDose :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem coarseDose_pos : 0 < coarseDose :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem fineWeight (j : Fin 4) : groupWeight (fineGroup j) fineDose = 1/10 := by
  unfold groupWeight
  rw [fineGroup_card]
  norm_num only [Nat.cast_ofNat]
  have he : -((47/250 : ℝ)*fineDose) = -Real.log (90/43) := by
    unfold fineDose
    ring
  rw [he, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem coarseWeight (b : Fin 2) : groupWeight (coarseGroup b) coarseDose = 1/10 := by
  unfold groupWeight
  rw [coarseGroup_card]
  norm_num only [Nat.cast_ofNat]
  have he : -((24/125 : ℝ)*coarseDose) = -Real.log (15/7) := by
    unfold coarseDose
    ring
  rw [he, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

def fineLevel (k : ℕ) : Fin 10 → ℝ := groupActivity (fineGroup ⟨k % 4, Nat.mod_lt _ (by omega)⟩)
def coarseLevel (k : ℕ) : Fin 10 → ℝ := groupActivity (coarseGroup ⟨k % 2, Nat.mod_lt _ (by omega)⟩)

def fineProgram : BlockProgram 10 where
  length := 4
  level := fineLevel
  duration := fun _ ↦ fineDose
  nonnegative := fun _ ↦ groupActivity_nonnegative _
  durations_nonnegative := fun _ ↦ fineDose_pos.le
  nonempty := fun k _ ↦ by
    unfold fineLevel
    rw [groupActivity_square_sum, fineGroup_card]
    norm_num
  budget := fun i ↦ by
    fin_cases i <;>
      norm_num [fineLevel, groupActivity, fineGroup, feature, fine, Fin.sum_univ_succ]

def coarseProgram (t : ℝ) (ht : 0 ≤ t) : BlockProgram 10 where
  length := 2
  level := coarseLevel
  duration := fun _ ↦ t
  nonnegative := fun _ ↦ groupActivity_nonnegative _
  durations_nonnegative := fun _ ↦ ht
  nonempty := fun k _ ↦ by
    unfold coarseLevel
    rw [groupActivity_square_sum, coarseGroup_card]
    norm_num
  budget := fun i ↦ by
    fin_cases i <;>
      norm_num [coarseLevel, groupActivity, coarseGroup, Fin.sum_univ_succ]

end
end MindFormal.A699Shared.FourPort
