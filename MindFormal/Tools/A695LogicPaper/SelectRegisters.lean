import MindFormal.Tools.A695LogicPaper.Assembly

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def selectRegisters : (m : ℕ) → ℕ → (Fin m → ℕ) → (Fin m → ℕ) → Builder (Fin m → ℕ)
  | 0,_,_,_ => ret Fin.elim0
  | m+1,flag,x,y => bind (put (.select flag (x 0) (y 0))) (fun z ↦
      bind (selectRegisters m flag (fun i ↦ x i.succ) (fun i ↦ y i.succ))
        (fun zs ↦ ret (Fin.cons z zs)))

theorem selectRegisters_safe (m flag : ℕ) (x y : Fin m → ℕ) :
    Safe (selectRegisters m flag x y) := by
  induction m with
  | zero => exact safe_ret _
  | succ m ih =>
    exact safe_bind _ _ (safe_put _) (fun _ ↦ safe_bind _ _ (ih _ _) (fun _ ↦ safe_ret _))

theorem selectRegisters_spec (m flag : ℕ) (x y : Fin m → ℕ) (n : ℕ) (v : Values)
    (hf : flag<n) (hx : ∀ i,x i<n) (hy : ∀ i,y i<n) :
    (selectRegisters m flag x y n).commands.length=m ∧
      (∀ i,(selectRegisters m flag x y n).result i<(selectRegisters m flag x y n).next) ∧
      ∀ i,evaluate (selectRegisters m flag x y n).commands v
        ((selectRegisters m flag x y n).result i)=
          if v flag%2=1 then v (y i) else v (x i) := by
  induction m generalizing n v with
  | zero => simp [selectRegisters,ret]
  | succ m ih =>
    let op := Operation.select flag (x 0) (y 0)
    let w := Function.update v n (op.eval v)
    have hpres : ∀ r,r<n → w r=v r := fun r hr ↦ Function.update_of_ne (by omega) _ _
    have hr := ih (fun i ↦ x i.succ) (fun i ↦ y i.succ) (n+1) w (by omega)
      (fun i ↦ by have hh := hx i.succ; omega) (fun i ↦ by have hh := hy i.succ; omega)
    let a := selectRegisters m flag (fun i ↦ x i.succ) (fun i ↦ y i.succ) (n+1)
    have hn : n+1≤a.next := by
      rw [(selectRegisters_safe m flag _ _ (n+1)).1]
      omega
    change ([Command.mk n op]++a.commands++[]).length=m+1 ∧
      (∀ i : Fin (m+1),(Fin.cons n a.result : Fin (m+1) → ℕ) i<a.next) ∧
      ∀ i : Fin (m+1),evaluate ([Command.mk n op]++a.commands++[]) v
        ((Fin.cons n a.result : Fin (m+1) → ℕ) i)=_
    refine ⟨?_,?_,?_⟩
    · have hl : a.commands.length=m := hr.1
      simp [hl]
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; omega
      | succ i => exact hr.2.1 i
    · rw [evaluate_append,evaluate_append]
      change ∀ i : Fin (m+1),evaluate a.commands w
        ((Fin.cons n a.result : Fin (m+1) → ℕ) i)=_
      intro i
      cases i using Fin.cases with
      | zero =>
        change evaluate a.commands w n=_
        rw [safe_preserves _ (selectRegisters_safe m flag _ _) (n+1) w n (by omega)]
        simp only [w,Function.update_self,op,Operation.eval]
      | succ i =>
        change evaluate a.commands w (a.result i)=_
        rw [hr.2.2 i,hpres flag hf,hpres _ (hx i.succ),hpres _ (hy i.succ)]

end MindFormal.A695LogicPaper.IntegerProgram
