import MindFormal.Tools.A695LogicPaper.BooleanCircuits

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic
open A630PaperPrograms

theorem run_append (xs ys : List Instruction) (mem : Memory) :
    run (xs++ys) mem=run ys (run xs mem) := by
  induction xs generalizing mem with
  | nil => rfl
  | cons g xs ih => exact ih _

theorem run_preserves (gs : List Instruction) (mem : Memory) (i : ℕ)
    (h : ∀ g∈gs,g.2.2≠i) : run gs mem i=mem i := by
  induction gs generalizing mem with
  | nil => rfl
  | cons g gs ih =>
    rw [run,ih _ (fun g hg ↦ h g (List.mem_cons_of_mem _ hg))]
    exact Function.update_of_ne (Ne.symm (h g (List.mem_cons_self))) _ _

theorem emitFullAdder_destinations (base : ℕ) (input : Fin 3 → ℕ)
    (g : Instruction) (hg : g∈emitFullAdder base input) : base≤g.2.2 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have hd := fullAdderCode_destinations a ha
  simp only [renamedInstruction,renamedWire,show ¬ a.2.2<3 by omega,↓reduceDIte]
  omega

theorem emitFullAdder_preserves (base : ℕ) (input : Fin 3 → ℕ) (mem : Memory)
    (i : ℕ) (hi : i<base) : run (emitFullAdder base input) mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by have hh := emitFullAdder_destinations base input g hg; omega)

def wordValue : {b : ℕ} → (Fin b → Bool) → ℕ
  | 0,_ => 0
  | b+1,w => (w 0).toNat+2*wordValue (fun i : Fin b ↦ w i.succ)

structure Adder (b : ℕ) where
  code : List Instruction
  sum : Fin b → ℕ
  carry : ℕ

def ripple : (b base : ℕ) → (Fin b → ℕ) → (Fin b → ℕ) → ℕ → Adder b
  | 0,_,_,_,carry => ⟨[],Fin.elim0,carry⟩
  | b+1,base,x,y,carry =>
    let first := emitFullAdder base ![x 0,y 0,carry]
    let rest := ripple b (base+17) (fun i ↦ x i.succ) (fun i ↦ y i.succ) (base+16)
    ⟨first++rest.code,Fin.cons (base+9) rest.sum,rest.carry⟩

theorem ripple_count (b base : ℕ) (x y : Fin b → ℕ) (carry : ℕ) :
    (ripple b base x y carry).code.length=17*b := by
  induction b generalizing base carry with
  | zero => rfl
  | succ b ih => simp only [ripple,List.length_append,emitFullAdder_length,ih]; omega

theorem ripple_destinations (b base : ℕ) (x y : Fin b → ℕ) (carry : ℕ)
    (g : Instruction) (hg : g∈(ripple b base x y carry).code) : base≤g.2.2 := by
  induction b generalizing base carry with
  | zero => simp [ripple] at hg
  | succ b ih =>
    rcases List.mem_append.mp hg with hf | hr
    · exact emitFullAdder_destinations _ _ _ hf
    · have hh := ih (base+17) (fun i ↦ x i.succ) (fun i ↦ y i.succ) (base+16) hr
      omega

theorem ripple_preserves (b base : ℕ) (x y : Fin b → ℕ) (carry : ℕ) (mem : Memory)
    (i : ℕ) (hi : i<base) : run (ripple b base x y carry).code mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by have hh := ripple_destinations b base x y carry g hg; omega)

/-- The width-b addition is a literal concatenation of b seventeen-gate
full adders. The final carry is retained; no overflow is silently discarded. -/
theorem ripple_correct (b base : ℕ) (x y : Fin b → ℕ) (carry : ℕ)
    (hx : ∀ i,x i<base) (hy : ∀ i,y i<base) (hc : carry<base) (mem : Memory) :
    let result := run (ripple b base x y carry).code mem
    wordValue (fun i ↦ result ((ripple b base x y carry).sum i))+
        2^b*(result (ripple b base x y carry).carry).toNat=
      wordValue (fun i ↦ mem (x i))+wordValue (fun i ↦ mem (y i))+(mem carry).toNat := by
  induction b generalizing base carry mem with
  | zero => simp [ripple,run,wordValue]
  | succ b ih =>
    let inputs : Fin 3 → ℕ := ![x 0,y 0,carry]
    let mid := run (emitFullAdder base inputs) mem
    let rest := ripple b (base+17) (fun i ↦ x i.succ) (fun i ↦ y i.succ) (base+16)
    let result := run rest.code mid
    have hi : ∀ i,inputs i<base := by intro i; fin_cases i <;> simp [inputs,hx,hy,hc]
    have hfirst := (emitFullAdder_correct base inputs hi mem).2.2
    have hr := ih (base+17) (fun i ↦ x i.succ) (fun i ↦ y i.succ) (base+16)
      (fun i ↦ (hx i.succ).trans_le (by omega))
      (fun i ↦ (hy i.succ).trans_le (by omega)) (by omega) mid
    have hzero : result (base+9)=mid (base+9) :=
      ripple_preserves b (base+17) _ _ (base+16) mid (base+9) (by omega)
    have hxm : (fun i : Fin b ↦ mid (x i.succ))=(fun i ↦ mem (x i.succ)) := by
      funext i
      exact emitFullAdder_preserves base inputs mem _ (hx i.succ)
    have hym : (fun i : Fin b ↦ mid (y i.succ))=(fun i ↦ mem (y i.succ)) := by
      funext i
      exact emitFullAdder_preserves base inputs mem _ (hy i.succ)
    dsimp only at hr
    rw [hxm,hym] at hr
    dsimp only [ripple]
    rw [run_append]
    change wordValue (fun i : Fin (b+1) ↦
        result (Fin.cons (α := fun _ : Fin (b+1) ↦ ℕ) (base+9) rest.sum i))+
        2^(b+1)*(result rest.carry).toNat=_
    rw [wordValue,Fin.cons_zero,hzero,pow_succ]
    have ht : wordValue (fun i : Fin b ↦
        result (Fin.cons (α := fun _ : Fin (b+1) ↦ ℕ) (base+9) rest.sum i.succ))=
        wordValue (fun i ↦ result (rest.sum i)) := rfl
    rw [ht,wordValue,wordValue]
    have hfirst' : (mid (base+9)).toNat+2*(mid (base+16)).toNat=
        (mem (x 0)).toNat+(mem (y 0)).toNat+(mem carry).toNat := by
      simpa [inputs,mid] using hfirst
    change wordValue (fun i ↦ result (rest.sum i))+2^b*(result rest.carry).toNat=
      wordValue (fun i : Fin b ↦ mem (x i.succ))+
        wordValue (fun i : Fin b ↦ mem (y i.succ))+(mid (base+16)).toNat at hr
    nlinarith [hr]

end MindFormal.A695LogicPaper.BooleanArithmetic
