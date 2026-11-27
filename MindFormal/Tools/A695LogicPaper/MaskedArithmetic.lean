import MindFormal.Tools.A695LogicPaper.WordArithmetic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic
open A630PaperPrograms
open scoped BigOperators

theorem wordValue_sum {b : ℕ} (w : Fin b → Bool) :
    wordValue w=∑ i : Fin b,2^i.val*(w i).toNat := by
  induction b with
  | zero => simp [wordValue]
  | succ b ih =>
    rw [wordValue,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem wordValue_append {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    wordValue (Fin.append x y)=wordValue x+2^a*wordValue y := by
  rw [wordValue_sum,Fin.sum_univ_add,wordValue_sum,wordValue_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp
  · apply Finset.sum_congr rfl
    intro i _
    simp [pow_add,Nat.mul_assoc]

def andCode (base x y : ℕ) : List Instruction :=
  [(x,x,base),(y,y,base+1),(base,base+1,base+2)]

theorem andCode_length (base x y : ℕ) : (andCode base x y).length=3 := rfl

theorem andCode_correct (base x y : ℕ) (hy : y<base) (mem : Memory) :
    run (andCode base x y) mem (base+2)=(mem x && mem y) := by
  have hy0 : y≠base := by omega
  simp [andCode,run,nor,hy0]

theorem andCode_destinations (base x y : ℕ) :
    ∀ g∈andCode base x y,base≤g.2.2 := by
  intro g hg
  simp only [andCode,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

theorem andCode_preserves (base x y : ℕ) (mem : Memory) (i : ℕ) (hi : i<base) :
    run (andCode base x y) mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by have hh := andCode_destinations base x y g hg; omega)

structure Mask (b : ℕ) where
  code : List Instruction
  word : Fin b → ℕ

def mask : (b base : ℕ) → (Fin b → ℕ) → ℕ → Mask b
  | 0,_,_,_ => ⟨[],Fin.elim0⟩
  | b+1,base,y,control =>
    let rest := mask b (base+3) (fun i ↦ y i.succ) control
    ⟨andCode base (y 0) control++rest.code,Fin.cons (base+2) rest.word⟩

theorem mask_count (b base : ℕ) (y : Fin b → ℕ) (control : ℕ) :
    (mask b base y control).code.length=3*b := by
  induction b generalizing base with
  | zero => rfl
  | succ b ih => simp only [mask,List.length_append,andCode_length,ih]; omega

theorem mask_destinations (b base : ℕ) (y : Fin b → ℕ) (control : ℕ) :
    ∀ g∈(mask b base y control).code,base≤g.2.2 := by
  induction b generalizing base with
  | zero => simp [mask]
  | succ b ih =>
    intro g hg
    rcases List.mem_append.mp hg with hf | hr
    · exact andCode_destinations _ _ _ g hf
    · have hh := ih (base+3) (fun i ↦ y i.succ) g hr
      omega

theorem mask_preserves (b base : ℕ) (y : Fin b → ℕ) (control : ℕ) (mem : Memory)
    (i : ℕ) (hi : i<base) : run (mask b base y control).code mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by have hh := mask_destinations b base y control g hg; omega)

theorem mask_word_bound (b base : ℕ) (y : Fin b → ℕ) (control : ℕ) :
    ∀ i,(mask b base y control).word i<base+3*b := by
  induction b generalizing base with
  | zero => intro i; exact i.elim0
  | succ b ih =>
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [mask,Fin.cons_zero]
      omega
    · have hh := ih (base+3) (fun i ↦ y i.succ) j
      simp only [mask,Fin.cons_succ]
      omega

/-- Every partial-product bit is computed by three literal NOR gates;
the controlling input and every source digit remain on paper. -/
theorem mask_correct (b base : ℕ) (y : Fin b → ℕ) (control : ℕ)
    (hy : ∀ i,y i<base) (hc : control<base) (mem : Memory) :
    ∀ i,run (mask b base y control).code mem ((mask b base y control).word i)=
      (mem (y i) && mem control) := by
  induction b generalizing base mem with
  | zero => intro i; exact i.elim0
  | succ b ih =>
    let mid := run (andCode base (y 0) control) mem
    have hr := ih (base+3) (fun i ↦ y i.succ)
      (fun i ↦ (hy i.succ).trans_le (by omega)) (by omega) mid
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [mask]
      rw [run_append,Fin.cons_zero]
      rw [mask_preserves _ _ _ _ _ (base+2) (by omega)]
      exact andCode_correct base (y 0) control hc mem
    · dsimp only [mask]
      rw [run_append,Fin.cons_succ,hr j]
      dsimp only [mid]
      rw [andCode_preserves _ _ _ _ _ (hy j.succ),andCode_preserves _ _ _ _ _ hc]

/-- Masking a word has its ordinary integer meaning, with no externally
computed partial-product word installed in any destination register. -/
theorem mask_value (b base : ℕ) (y : Fin b → ℕ) (control : ℕ)
    (hy : ∀ i,y i<base) (hc : control<base) (mem : Memory) :
    wordValue (fun i ↦ run (mask b base y control).code mem ((mask b base y control).word i))=
      (mem control).toNat*wordValue (fun i ↦ mem (y i)) := by
  simp only [mask_correct b base y control hy hc mem]
  cases mem control <;> simp [wordValue_zero]

end MindFormal.A695LogicPaper.BooleanArithmetic
