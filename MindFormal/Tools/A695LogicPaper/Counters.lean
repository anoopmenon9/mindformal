import MindFormal.Tools.A695LogicPaper.Assembly

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

/-- A shared native addition chain computes all counter values. The
unrolled traversal subsequently wires these registers into every tuple. -/
def chain : (q : ℕ) → ℕ → ℕ → Builder (Fin (q+1) → ℕ)
  | 0,_,current => ret (fun _ ↦ current)
  | q+1,one,current => bind (put (.add current one)) (fun next ↦
      bind (chain q one next) (fun xs ↦ ret (Fin.cons current xs)))

theorem chain_safe (q one current : ℕ) : Safe (chain q one current) := by
  induction q generalizing current with
  | zero => exact safe_ret _
  | succ q ih =>
    exact safe_bind _ _ (safe_put _)
      (fun _ ↦ safe_bind _ _ (ih _) (fun _ ↦ safe_ret _))

theorem chain_spec (q one current n : ℕ) (ho : one<n) (hc : current<n)
    (v : Values) (hone : v one=1) :
    (chain q one current n).commands.length=q ∧
      (∀ i,(chain q one current n).result i<(chain q one current n).next) ∧
      ∀ i,evaluate (chain q one current n).commands v ((chain q one current n).result i)=
        v current+i.val := by
  induction q generalizing current n v with
  | zero => simp [chain,ret,evaluate,hc]
  | succ q ih =>
    let w := Function.update v n (v current+v one)
    have hon : one≠n := by omega
    have hcn : current≠n := by omega
    have hwo : w one=1 := by simp only [w,Function.update_of_ne hon,hone]
    have hr := ih n (n+1) (by omega) (by omega) w hwo
    let a := chain q one n (n+1)
    have hn : n+1≤a.next := by rw [(chain_safe q one n (n+1)).1]; omega
    have hpres : evaluate a.commands w current=v current := by
      rw [safe_preserves _ (chain_safe q one n) (n+1) w current (by omega)]
      exact Function.update_of_ne hcn _ _
    change ([Command.mk n (.add current one)]++a.commands++[]).length=q+1 ∧
      (∀ i : Fin (q+2),(Fin.cons current a.result : Fin (q+2) → ℕ) i<a.next) ∧
      ∀ i : Fin (q+2),evaluate ([Command.mk n (.add current one)]++a.commands++[]) v
        ((Fin.cons current a.result : Fin (q+2) → ℕ) i)=v current+i.val
    refine ⟨?_,?_,?_⟩
    · have hl : a.commands.length=q := hr.1
      simp [hl]
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; omega
      | succ i => exact hr.2.1 i
    · rw [evaluate_append,evaluate_append]
      change ∀ i : Fin (q+2),evaluate a.commands w
        ((Fin.cons current a.result : Fin (q+2) → ℕ) i)=v current+i.val
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero,Fin.val_zero,Nat.add_zero] using hpres
      | succ i =>
        have hv := hr.2.2 i
        change evaluate a.commands w (a.result i)=_
        rw [hv]
        simp only [w,Function.update_self,hone,Fin.val_succ]
        omega

end MindFormal.A695LogicPaper.IntegerProgram
