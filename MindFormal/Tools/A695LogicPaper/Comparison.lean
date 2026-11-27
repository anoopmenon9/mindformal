import MindFormal.Tools.A695LogicPaper.Multiplication

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic
open A630PaperPrograms

def invert : (b base : ℕ) → (Fin b → ℕ) → Mask b
  | 0,_,_ => ⟨[],Fin.elim0⟩
  | b+1,base,y =>
    let rest := invert b (base+1) (fun i ↦ y i.succ)
    ⟨(y 0,y 0,base)::rest.code,Fin.cons base rest.word⟩

theorem invert_count (b base : ℕ) (y : Fin b → ℕ) :
    (invert b base y).code.length=b := by
  induction b generalizing base with
  | zero => rfl
  | succ b ih => simp only [invert,List.length_cons,ih]

theorem invert_destinations (b base : ℕ) (y : Fin b → ℕ) :
    ∀ g∈(invert b base y).code,base≤g.2.2 := by
  induction b generalizing base with
  | zero => simp [invert]
  | succ b ih =>
    intro g hg
    rcases List.mem_cons.mp hg with he | hh
    · subst g
      exact le_rfl
    · have h := ih (base+1) (fun i ↦ y i.succ) g hh
      omega

theorem invert_preserves (b base : ℕ) (y : Fin b → ℕ) (mem : Memory)
    (i : ℕ) (hi : i<base) : run (invert b base y).code mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by have hh := invert_destinations b base y g hg; omega)

theorem invert_bound (b base : ℕ) (y : Fin b → ℕ) :
    ∀ i,(invert b base y).word i<base+b := by
  induction b generalizing base with
  | zero => intro i; exact i.elim0
  | succ b ih =>
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [invert,Fin.cons_zero]
      omega
    · have hh := ih (base+1) (fun i ↦ y i.succ) j
      simp only [invert,Fin.cons_succ]
      omega

theorem invert_correct (b base : ℕ) (y : Fin b → ℕ) (hy : ∀ i,y i<base) (mem : Memory) :
    ∀ i,run (invert b base y).code mem ((invert b base y).word i)= !(mem (y i)) := by
  induction b generalizing base mem with
  | zero => intro i; exact i.elim0
  | succ b ih =>
    let mid := Function.update mem base (nor (mem (y 0)) (mem (y 0)))
    have hr := ih (base+1) (fun i ↦ y i.succ)
      (fun i ↦ (hy i.succ).trans_le (by omega)) mid
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [invert,run]
      rw [Fin.cons_zero,invert_preserves _ _ _ _ base (by omega)]
      simp only [Function.update_self,nor,Bool.or_self]
    · dsimp only [invert,run]
      rw [Fin.cons_succ,hr j]
      dsimp only [mid]
      rw [Function.update_of_ne (by have hh := hy j.succ; omega)]

theorem wordValue_complement {b : ℕ} (w : Fin b → Bool) :
    wordValue (fun i ↦ !(w i))+wordValue w+1=2^b := by
  induction b with
  | zero => simp [wordValue]
  | succ b ih =>
    have hh := ih (fun i ↦ w i.succ)
    cases hw : w 0 <;> simp only [wordValue,hw,Bool.not_false,Bool.not_true,
      Bool.toNat_false,Bool.toNat_true,pow_succ] <;> omega

structure Comparison where
  code : List Instruction
  ge : ℕ

def compare (b base : ℕ) (x y : Fin b → ℕ) (one : ℕ) : Comparison :=
  let negative := invert b base y
  let addition := ripple b (base+b) x negative.word one
  ⟨negative.code++addition.code,addition.carry⟩

theorem compare_count (b base : ℕ) (x y : Fin b → ℕ) (one : ℕ) :
    (compare b base x y one).code.length=18*b := by
  simp only [compare,List.length_append,invert_count,ripple_count]
  omega

/-- The comparison is the actual retained subtraction carry. Equal inputs
are handled by the same circuit and fixed tie convention. -/
theorem compare_correct (b base : ℕ) (x y : Fin b → ℕ) (one : ℕ)
    (hx : ∀ i,x i<base) (hy : ∀ i,y i<base) (ho : one<base)
    (mem : Memory) (hone : mem one=true) :
    run (compare b base x y one).code mem (compare b base x y one).ge=true ↔
      wordValue (fun i ↦ mem (y i))≤wordValue (fun i ↦ mem (x i)) := by
  let negative := invert b base y
  let mid := run negative.code mem
  let addition := ripple b (base+b) x negative.word one
  let result := run addition.code mid
  have hmx : (fun i ↦ mid (x i))=(fun i ↦ mem (x i)) := by
    funext i
    exact invert_preserves b base y mem _ (hx i)
  have hmy : (fun i ↦ mid (negative.word i))=(fun i ↦ !(mem (y i))) := by
    funext i
    exact invert_correct b base y hy mem i
  have hmone : mid one=true := (invert_preserves b base y mem one ho).trans hone
  have hh := ripple_correct b (base+b) x negative.word one
    (fun i ↦ (hx i).trans_le (by omega)) (invert_bound b base y)
    (ho.trans_le (by omega)) mid
  dsimp only at hh
  rw [hmx,hmy,hmone] at hh
  have hc := wordValue_complement (fun i ↦ mem (y i))
  have hs := wordValue_bound (fun i ↦ result (addition.sum i))
  dsimp only [compare]
  rw [run_append]
  change result addition.carry=true ↔ _
  change wordValue (fun i ↦ result (addition.sum i))+
    2^b*(result addition.carry).toNat=
      wordValue (fun i ↦ mem (x i))+wordValue (fun i ↦ !(mem (y i)))+1 at hh
  cases h : result addition.carry with
  | false =>
    simp only [h,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at hh
    constructor
    · intro he
      cases he
    · intro hge
      exfalso
      omega
  | true =>
    simp only [h,Bool.toNat_true,Nat.mul_one] at hh
    constructor
    · intro _
      omega
    · intro _
      rfl

end MindFormal.A695LogicPaper.BooleanArithmetic
