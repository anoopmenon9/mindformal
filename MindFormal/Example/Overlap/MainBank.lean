import MindFormal.Example.Overlap.TestRows
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The source's nine-content matrix (7) and exact two-copy lift.
Names are T,D0,D1,D2,H1,H2,H3,H4,P in that order. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

def nineWeight (i j : Fin 9) : ℚ :=
  if j = 0 ∧ (i = 4 ∨ i = 5) then 1 else
  if j = 1 ∧ (i = 6 ∨ i = 7) then 1 else
  if j = 2 ∧ (i = 4 ∨ i = 6) then 1 else
  if j = 3 ∧ (i = 4 ∨ i = 5) then 1 else
  if i = j ∧ 4 ≤ i.val ∧ i.val < 8 then 2 else 0

def name (i : Fin 18) : Fin 9 := ⟨i.val/2,by have := i.isLt; omega⟩
def copy (i : Fin 18) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
def named (i : Fin 9) (a : Fin 2) : Fin 18 := ⟨2*i.val+a.val,by have := i.isLt; have := a.isLt; omega⟩

theorem name_copy (i : Fin 9) (a : Fin 2) : name (named i a) = i ∧ copy (named i a) = a := by
  constructor <;> apply Fin.ext <;> dsimp [name,copy,named]
  all_goals have := i.isLt; have := a.isLt; omega

theorem named_name_copy (i : Fin 18) : named (name i) (copy i) = i := by
  apply Fin.ext
  dsimp [name,copy,named]
  omega

def mainRationalWeight (k : Fin 324) : ℚ := nineWeight (name (receiver k)) (name (sender k))/2

private theorem main_nonnegative : ∀ k, (0 : ℚ) ≤ mainRationalWeight k := by decide +kernel
private theorem main_capped : ∀ k, mainRationalWeight k ≤ 2 := by decide +kernel
private theorem main_sparse : (Finset.univ.filter (fun k ↦ (0 : ℚ) < mainRationalWeight k)).card = 48 := by decide +kernel
private theorem main_no_primary : ∀ k, receiver k = 16 ∨ sender k = 16 → mainRationalWeight k = 0 := by decide +kernel

def mainBank : Bank where
  weight := fun k ↦ (mainRationalWeight k : ℝ)
  nonnegative := fun k ↦ by exact_mod_cast main_nonnegative k
  capped := fun k ↦ by exact_mod_cast main_capped k
  sparse := by
    have he : (Finset.univ.filter (fun k ↦ (0 : ℝ) < (mainRationalWeight k : ℝ))) =
        Finset.univ.filter (fun k ↦ (0 : ℚ) < mainRationalWeight k) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Rat.cast_pos]
    rw [he,main_sparse]
  no_primary := fun k hk ↦ by exact_mod_cast main_no_primary k hk

theorem main_bank_exact_lift (i j : Fin 9) (a b : Fin 2) :
    mainBank.matrix (named i a) (named j b) = (nineWeight i j : ℝ)/2 := by
  simp only [Bank.matrix,mainBank,mainRationalWeight,(edge_decode _ _).1,
    (edge_decode _ _).2,(name_copy i a).1,(name_copy j b).1,Rat.cast_div,Rat.cast_ofNat]

theorem main_bank_count : mainBank.support.card = 48 := by
  change (Finset.univ.filter (fun k ↦ (0 : ℝ) < (mainRationalWeight k : ℝ))).card = 48
  have he : (Finset.univ.filter (fun k ↦ (0 : ℝ) < (mainRationalWeight k : ℝ))) =
      Finset.univ.filter (fun k ↦ (0 : ℚ) < mainRationalWeight k) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Rat.cast_pos]
  rw [he,main_sparse]

theorem main_bank_value_set (k : Fin 324) : mainBank.weight k = 0 ∨
    mainBank.weight k = 1/2 ∨ mainBank.weight k = 1 := by
  change (mainRationalWeight k : ℝ) = 0 ∨
    (mainRationalWeight k : ℝ) = 1/2 ∨ (mainRationalWeight k : ℝ) = 1
  have hq : ∀ k, mainRationalWeight k = 0 ∨ mainRationalWeight k = 1/2 ∨
      mainRationalWeight k = 1 := by decide +kernel
  rcases hq k with h | h | h
  · left; rw [h]; norm_num
  · right; left; rw [h]; norm_num
  · right; right; rw [h]; norm_num

def sourceSet (i : Fin 4) : Finset (Fin 18) := {named (i.castLE (by decide : 4 ≤ 9)) 0,
  named (i.castLE (by decide : 4 ≤ 9)) 1}

end
end MindFormal.OverlapSource
