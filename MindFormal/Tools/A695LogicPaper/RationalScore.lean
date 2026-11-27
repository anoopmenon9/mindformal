import MindFormal.Tools.A695LogicPaper.RationalTable
import MindFormal.Tools.A695LogicPaper.ColumnScore

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
open scoped BigOperators

variable {m n : ℕ}

theorem columnSum_affine (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (a b : ℚ) (u : Fin (m+1) → ℕ) (j : Fin (n+1)) :
    columnSum (fun i j ↦ a*pay i j+b) u j=
      a*columnSum pay u j+b*(∑ i,u i : ℕ) := by
  simp only [columnSum,Nat.cast_sum,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem minimumColumn_affine (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (a b : ℚ) (ha : 0≤a) (u : Fin (m+1) → ℕ) :
    minimumColumn (fun i j ↦ a*pay i j+b) u=
      a*minimumColumn pay u+b*(∑ i,u i : ℕ) := by
  have hm : ∀ x y : ℚ,
      a*min x y+b*(∑ i,u i : ℕ)=
        min (a*x+b*(∑ i,u i : ℕ)) (a*y+b*(∑ i,u i : ℕ)) := by
    intro x y
    rcases le_total x y with h | h
    · rw [min_eq_left h,min_eq_left (by nlinarith)]
    · rw [min_eq_right h,min_eq_right (by nlinarith)]
  unfold minimumColumn
  simp_rw [columnSum_affine]
  exact (Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty
    (fun x : ℚ ↦ a*x+b*(∑ i,u i : ℕ)) hm).symm

def encodedTable (pay : Fin (m+1) → Fin (n+1) → ℚ) :
    Fin (m+1) → Fin (n+1) → ℕ := fun i j ↦
  naturalEntry (fun z : Fin (m+1) × Fin (n+1) ↦ pay z.1 z.2) (i,j)

theorem encodedTable_cast (pay : Fin (m+1) → Fin (n+1) → ℚ) :
    (fun i j ↦ (encodedTable pay i j : ℚ))=
      (fun i j ↦ (denominator (fun z : Fin (m+1) × Fin (n+1) ↦ pay z.1 z.2) : ℚ)*pay i j+
        tableOffset (fun z : Fin (m+1) × Fin (n+1) ↦ pay z.1 z.2)) := by
  funext i j
  exact naturalEntry_cast _ _

theorem tableScore_cast (pay : Fin (m+1) → Fin (n+1) → ℕ)
    (u : Fin (m+1) → ℕ) :
    (IntegerProgram.tableScore pay u : ℚ)=minimumColumn (fun i j ↦ (pay i j : ℚ)) u := by
  unfold IntegerProgram.tableScore minimumColumn columnSum
  rw [Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (fun z : ℕ ↦ (z : ℚ))
    (fun x y ↦ by exact_mod_cast (min_def x y))]
  congr 1
  funext j
  simp

/-- A normalized trial comparison is unchanged by the computed integer
representation. Rejected tuples are still evaluated but cannot replace the
current normalized best. -/
theorem encoded_minimum_lt (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (Q : ℕ) (old trial : Fin (m+1) → ℕ)
    (ho : ∑ i,old i=Q) (ht : ∑ i,trial i=Q) :
    IntegerProgram.tableScore (encodedTable pay) old<
      IntegerProgram.tableScore (encodedTable pay) trial ↔
        minimumColumn pay old< minimumColumn pay trial := by
  have hd : (0 : ℚ)<denominator (fun z : Fin (m+1) × Fin (n+1) ↦ pay z.1 z.2) := by
    exact_mod_cast denominator_pos (fun z : Fin (m+1) × Fin (n+1) ↦ pay z.1 z.2)
  have ho' := tableScore_cast (encodedTable pay) old
  have ht' := tableScore_cast (encodedTable pay) trial
  rw [encodedTable_cast,minimumColumn_affine _ _ _ hd.le,ho] at ho'
  rw [encodedTable_cast,minimumColumn_affine _ _ _ hd.le,ht] at ht'
  rw [← Nat.cast_lt (α := ℚ),ho',ht']
  constructor <;> intro h <;> nlinarith

end MindFormal.A695LogicPaper.SecurityProgram
