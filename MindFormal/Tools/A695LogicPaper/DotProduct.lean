import MindFormal.Tools.A695LogicPaper.Assembly

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram
open scoped BigOperators

def dot : (m : ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → ℕ → Builder ℕ
  | 0,_,_,zeroReg => ret zeroReg
  | m+1,x,y,zeroReg =>
    bind (dot m (fun i ↦ x i.succ) (fun i ↦ y i.succ) zeroReg) (fun rest ↦
      bind (put (.mul (x 0) (y 0))) (fun product ↦ put (.add rest product)))

theorem dot_safe (m : ℕ) (x y : Fin m → ℕ) (zeroReg : ℕ) : Safe (dot m x y zeroReg) := by
  induction m with
  | zero => exact safe_ret _
  | succ m ih => exact safe_bind _ _ (ih _ _) (fun _ ↦
      safe_bind _ _ (safe_put _) (fun _ ↦ safe_put _))

/-- All row products and their additions are actually represented.
The same native sum is used for every column, including rejected tuples. -/
theorem dot_spec (m : ℕ) (x y : Fin m → ℕ) (zeroReg n : ℕ)
    (hx : ∀ i,x i<n) (hy : ∀ i,y i<n) (hz : zeroReg<n)
    (v : Values) (hzero : v zeroReg=0) :
    (dot m x y zeroReg n).commands.length=2*m ∧
      (dot m x y zeroReg n).result<(dot m x y zeroReg n).next ∧
      evaluate (dot m x y zeroReg n).commands v (dot m x y zeroReg n).result=
        ∑ i,v (x i)*v (y i) := by
  induction m generalizing n with
  | zero => simp [dot,ret,evaluate,hz,hzero]
  | succ m ih =>
    let tail := dot m (fun i ↦ x i.succ) (fun i ↦ y i.succ) zeroReg
    let a := tail n
    let middle := evaluate a.commands v
    have hr := ih (fun i ↦ x i.succ) (fun i ↦ y i.succ) n
      (fun i ↦ hx i.succ) (fun i ↦ hy i.succ) hz
    have hlen : a.commands.length=2*m := hr.1
    have hab : a.result<a.next := hr.2.1
    have hav : middle a.result=∑ i : Fin m,v (x i.succ)*v (y i.succ) := hr.2.2
    have hmx : middle (x 0)=v (x 0) :=
      safe_preserves tail (dot_safe _ _ _ _) n v (x 0) (hx 0)
    have hmy : middle (y 0)=v (y 0) :=
      safe_preserves tail (dot_safe _ _ _ _) n v (y 0) (hy 0)
    change (a.commands++[Command.mk a.next (.mul (x 0) (y 0)),
      Command.mk (a.next+1) (.add a.result a.next)]).length=
        2*(m+1) ∧ a.next+1<a.next+1+1 ∧
      evaluate (a.commands++[Command.mk a.next (.mul (x 0) (y 0)),
        Command.mk (a.next+1) (.add a.result a.next)]) v
        (a.next+1)=∑ i,v (x i)*v (y i)
    refine ⟨?_,by omega,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil,hlen]
      omega
    · rw [evaluate_append]
      change evaluate [Command.mk a.next (.mul (x 0) (y 0)),
        Command.mk (a.next+1) (.add a.result a.next)]
        middle (a.next+1)=_
      simp only [evaluate,Command.eval,Operation.eval,Function.update_self,
        Function.update_of_ne (ne_of_lt hab)]
      rw [hav,hmx,hmy,Fin.sum_univ_succ]
      omega

end MindFormal.A695LogicPaper.IntegerProgram
