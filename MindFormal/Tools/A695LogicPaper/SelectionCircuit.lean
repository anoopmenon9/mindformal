import MindFormal.Tools.A695LogicPaper.Comparison

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic
open A630PaperPrograms

def muxCode : List Instruction := [(2,2,3),(0,2,4),(1,3,5),(4,5,6)]

theorem muxCode_destinations : ∀ g∈muxCode,3≤g.2.2 := by decide

theorem muxCode_correct (mem : Memory) :
    run muxCode mem 6=(if mem 2 then mem 1 else mem 0) := by
  cases h0 : mem 0 <;> cases h1 : mem 1 <;> cases h2 : mem 2 <;>
    norm_num [muxCode,run,nor,Function.update_apply,h0,h1,h2]

def emitMux (base : ℕ) (input : Fin 3 → ℕ) : List Instruction :=
  muxCode.map (renamedInstruction (renamedWire 3 base input))

theorem emitMux_length (base : ℕ) (input : Fin 3 → ℕ) : (emitMux base input).length=4 := by
  simp [emitMux,muxCode]

theorem emitMux_correct (base : ℕ) (input : Fin 3 → ℕ) (hi : ∀ i,input i<base) (mem : Memory) :
    run (emitMux base input) mem (base+3)=
      (if mem (input 2) then mem (input 1) else mem (input 0)) := by
  have hr := run_renamed 3 base input hi muxCode muxCode_destinations mem 6
  have hh := muxCode_correct (fun i ↦ mem (renamedWire 3 base input i))
  rw [← hr] at hh
  simpa [emitMux,renamedWire] using hh

theorem emitMux_destinations (base : ℕ) (input : Fin 3 → ℕ) :
    ∀ g∈emitMux base input,base≤g.2.2 := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have hd := muxCode_destinations a ha
  simp only [renamedInstruction,renamedWire,show ¬ a.2.2<3 by omega,↓reduceDIte]
  omega

theorem emitMux_preserves (base : ℕ) (input : Fin 3 → ℕ) (mem : Memory)
    (i : ℕ) (hi : i<base) : run (emitMux base input) mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by have hh := emitMux_destinations base input g hg; omega)

def selectWords : (b base : ℕ) → (Fin b → ℕ) → (Fin b → ℕ) → ℕ → Mask b
  | 0,_,_,_,_ => ⟨[],Fin.elim0⟩
  | b+1,base,x,y,control =>
    let first := emitMux base ![x 0,y 0,control]
    let rest := selectWords b (base+4) (fun i ↦ x i.succ) (fun i ↦ y i.succ) control
    ⟨first++rest.code,Fin.cons (base+3) rest.word⟩

theorem selectWords_count (b base : ℕ) (x y : Fin b → ℕ) (control : ℕ) :
    (selectWords b base x y control).code.length=4*b := by
  induction b generalizing base with
  | zero => rfl
  | succ b ih => simp only [selectWords,List.length_append,emitMux_length,ih]; omega

theorem selectWords_destinations (b base : ℕ) (x y : Fin b → ℕ) (control : ℕ) :
    ∀ g∈(selectWords b base x y control).code,base≤g.2.2 := by
  induction b generalizing base with
  | zero => simp [selectWords]
  | succ b ih =>
    intro g hg
    rcases List.mem_append.mp hg with hh | hr
    · exact emitMux_destinations _ _ _ hh
    · have h := ih (base+4) (fun i ↦ x i.succ) (fun i ↦ y i.succ) g hr
      omega

theorem selectWords_preserves (b base : ℕ) (x y : Fin b → ℕ) (control : ℕ) (mem : Memory)
    (i : ℕ) (hi : i<base) : run (selectWords b base x y control).code mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by
    have hh := selectWords_destinations b base x y control g hg
    omega)

theorem selectWords_bound (b base : ℕ) (x y : Fin b → ℕ) (control : ℕ) :
    ∀ i,(selectWords b base x y control).word i<base+4*b := by
  induction b generalizing base with
  | zero => intro i; exact i.elim0
  | succ b ih =>
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [selectWords,Fin.cons_zero]
      omega
    · have hh := ih (base+4) (fun i ↦ x i.succ) (fun i ↦ y i.succ) j
      simp only [selectWords,Fin.cons_succ]
      omega

/-- Conditional register selection is performed by four gates per bit.
Both alternatives remain represented and the comparison is never pruned. -/
theorem selectWords_correct (b base : ℕ) (x y : Fin b → ℕ) (control : ℕ)
    (hx : ∀ i,x i<base) (hy : ∀ i,y i<base) (hc : control<base) (mem : Memory) :
    ∀ i,run (selectWords b base x y control).code mem ((selectWords b base x y control).word i)=
      (if mem control then mem (y i) else mem (x i)) := by
  induction b generalizing base mem with
  | zero => intro i; exact i.elim0
  | succ b ih =>
    let inputs : Fin 3 → ℕ := ![x 0,y 0,control]
    let mid := run (emitMux base inputs) mem
    have hi : ∀ i,inputs i<base := by intro i; fin_cases i <;> simp [inputs,hx,hy,hc]
    have hr := ih (base+4) (fun i ↦ x i.succ) (fun i ↦ y i.succ)
      (fun i ↦ (hx i.succ).trans_le (by omega))
      (fun i ↦ (hy i.succ).trans_le (by omega)) (by omega) mid
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [selectWords]
      rw [run_append,Fin.cons_zero,selectWords_preserves _ _ _ _ _ _ (base+3) (by omega)]
      exact emitMux_correct base inputs hi mem
    · dsimp only [selectWords]
      rw [run_append,Fin.cons_succ,hr j]
      dsimp only [mid]
      simp only [emitMux_preserves base inputs mem _ hc,
        emitMux_preserves base inputs mem _ (hx j.succ),
        emitMux_preserves base inputs mem _ (hy j.succ)]

end MindFormal.A695LogicPaper.BooleanArithmetic
