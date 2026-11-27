import MindFormal.Tools.A695LogicPaper.SecurityEnumeration

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
open scoped BigOperators

/-- The cumulative-count test is implemented by subtraction and a strict
comparison, with a declared last-coordinate fallback on malformed input. -/
def selectCount : {m : ℕ} → (Fin (m+1) → ℕ) → ℕ → Fin (m+1)
  | 0,_,_ => 0
  | m+1,c,k => if k<c 0 then 0 else
      (selectCount (fun i : Fin (m+1) ↦ c i.succ) (k-c 0)).succ

theorem selectCount_first {m : ℕ} (c : Fin (m+2) → ℕ) (k : ℕ) (h : k<c 0) :
    selectCount c k=0 := by simp [selectCount,h]

theorem selectCount_tail {m : ℕ} (c : Fin (m+2) → ℕ) (k : ℕ) :
    selectCount c (c 0+k)=(selectCount (fun i : Fin (m+1) ↦ c i.succ) k).succ := by
  simp only [selectCount,show ¬c 0+k<c 0 by omega,↓reduceIte,Nat.add_sub_cancel_left]

/-- Exact histogram of the computed cumulative selection. No random
integer or chosen distribution is an algorithmic input to this proof. -/
theorem selectCount_histogram {m : ℕ} (c : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    (∑ k ∈ Finset.range (∑ j,c j),if selectCount c k=i then 1 else 0)=c i := by
  induction m with
  | zero =>
    have hi : i=0 := by apply Fin.ext; simp
    simp [selectCount,hi]
  | succ m ih =>
    rw [Fin.sum_univ_succ,Finset.sum_range_add]
    cases i using Fin.cases with
    | zero =>
      have hf : (∑ k ∈ Finset.range (c 0),if selectCount c k=0 then 1 else 0)=c 0 := by
        have hh : ∀ k∈Finset.range (c 0),selectCount c k=0 :=
          fun k hk ↦ selectCount_first c k (Finset.mem_range.mp hk)
        simp only [Finset.sum_congr rfl (fun k hk ↦ ite_eq_left (hh k hk))]
        simp
      rw [hf]
      simp only [selectCount_tail,Fin.succ_ne_zero,↓reduceIte,Finset.sum_const_zero,
        add_zero]
    | succ i =>
      have hf : (∑ k ∈ Finset.range (c 0),if selectCount c k=i.succ then 1 else 0)=0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [selectCount_first c k (Finset.mem_range.mp hk)]
        have he : (0 : Fin (m+2))≠i.succ := Ne.symm (Fin.succ_ne_zero i)
        simp [he]
      rw [hf,zero_add]
      simpa only [selectCount_tail,Fin.succ_inj] using
        ih (fun j : Fin (m+1) ↦ c j.succ) i

theorem select_grid_histogram {m Q : ℕ} (g : MindFormal.Security.Grid m Q)
    (i : Fin (m+1)) :
    (∑ k ∈ Finset.range Q,if selectCount g.val k=i then 1 else 0)=g.val i := by
  simpa only [g.property] using selectCount_histogram g.val i

end MindFormal.A695LogicPaper.SecurityProgram
