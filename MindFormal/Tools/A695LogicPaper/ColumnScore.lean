import MindFormal.Tools.A695LogicPaper.ColumnMinimum

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram
open scoped BigOperators

theorem le_fold_min (a t : ℕ) (xs : List ℕ) :
    t≤xs.foldl min a ↔ t≤a ∧ ∀ z∈xs,t≤z := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,le_min_iff,List.mem_cons,
      forall_eq_or_imp]; tauto

def columnScore {m n : ℕ} (x : Fin m → ℕ) (pay : Fin m → Fin (n+1) → ℕ)
    (zeroReg : ℕ) : Builder ℕ :=
  bind (dot m x (fun i ↦ pay i 0) zeroReg) (fun first ↦
    minDots x zeroReg (List.ofFn (fun j : Fin n ↦ fun i ↦ pay i j.succ)) first)

def tableScore {m n : ℕ} (pay : Fin m → Fin (n+1) → ℕ)
    (x : Fin m → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i,x i*pay i j)

theorem minValue_columns {m n : ℕ} (x : Fin m → ℕ)
    (pay : Fin m → Fin (n+1) → ℕ) (v : Values) :
    minValue x (List.ofFn (fun j : Fin n ↦ fun i ↦ pay i j.succ)) v
      (∑ i,v (x i)*v (pay i 0))=
        tableScore (fun i j ↦ v (pay i j)) (fun i ↦ v (x i)) := by
  apply eq_of_forall_le_iff
  intro t
  simp only [minValue,le_fold_min,tableScore,Finset.le_inf'_iff,Finset.mem_univ,
    forall_const,List.forall_mem_map,List.forall_mem_ofFn_iff]
  constructor
  · rintro ⟨h0,hs⟩ j
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact hs j
  · intro h
    exact ⟨h 0,fun j ↦ h j.succ⟩

theorem columnScore_safe {m n : ℕ} (x : Fin m → ℕ)
    (pay : Fin m → Fin (n+1) → ℕ) (zeroReg : ℕ) : Safe (columnScore x pay zeroReg) :=
  safe_bind _ _ (dot_safe _ _ _ _) (fun _ ↦ minDots_safe _ _ _ _)

theorem columnScore_spec {m n : ℕ} (x : Fin m → ℕ)
    (pay : Fin m → Fin (n+1) → ℕ) (zeroReg fresh : ℕ) (v : Values)
    (hx : ∀ i,x i<fresh) (hp : ∀ i j,pay i j<fresh) (hz : zeroReg<fresh)
    (hzero : v zeroReg=0) :
    (columnScore x pay zeroReg fresh).commands.length=2*m+n*(2*m+2) ∧
      (columnScore x pay zeroReg fresh).result<(columnScore x pay zeroReg fresh).next ∧
      evaluate (columnScore x pay zeroReg fresh).commands v
        (columnScore x pay zeroReg fresh).result=
          tableScore (fun i j ↦ v (pay i j)) (fun i ↦ v (x i)) := by
  let a := dot m x (fun i ↦ pay i 0) zeroReg fresh
  let w := evaluate a.commands v
  let cols := List.ofFn (fun j : Fin n ↦ fun i ↦ pay i j.succ)
  have ha := dot_spec m x (fun i ↦ pay i 0) zeroReg fresh hx (fun i ↦ hp i 0) hz v hzero
  have hn := safe_next_le _ (dot_safe m x (fun i ↦ pay i 0) zeroReg) fresh
  have hpres : ∀ r,r<fresh → w r=v r := fun r hr ↦
    safe_preserves _ (dot_safe _ _ _ _) fresh v r hr
  have hcols : ∀ y∈cols,∀ i,y i<a.next := by
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact fun i ↦ (hp i j.succ).trans_le hn
  have hb := minDots_spec x zeroReg cols a.result a.next w
    (fun i ↦ (hx i).trans_le hn) hcols (hz.trans_le hn) ha.2.1
    ((hpres zeroReg hz).trans hzero)
  change (a.commands++(minDots x zeroReg cols a.result a.next).commands).length=_ ∧ _ ∧ _
  refine ⟨?_,hb.2.1,?_⟩
  · have hla : a.commands.length=2*m := ha.1
    simp only [List.length_append,hla,hb.1,cols,List.length_ofFn]
  · change evaluate (a.commands++(minDots x zeroReg cols a.result a.next).commands) v
      (minDots x zeroReg cols a.result a.next).result=_
    rw [evaluate_append]
    change evaluate (minDots x zeroReg cols a.result a.next).commands w
      (minDots x zeroReg cols a.result a.next).result=_
    rw [hb.2.2]
    have hav : w a.result=∑ i,v (x i)*v (pay i 0) := ha.2.2
    rw [hav]
    have he : minValue x cols w (∑ i,v (x i)*v (pay i 0))=
        minValue x cols v (∑ i,v (x i)*v (pay i 0)) := by
      unfold minValue
      congr 1
      apply List.map_congr_left
      intro y hy
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
      apply Finset.sum_congr rfl
      intro i _
      rw [hpres _ (hx i),hpres _ (hp i j.succ)]
    rw [he]
    exact minValue_columns x pay v

end MindFormal.A695LogicPaper.IntegerProgram
