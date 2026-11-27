import MindFormal.Tools.A695LogicPaper.BooleanArithmetic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic
open A630PaperPrograms

abbrev Instruction := ℕ × ℕ × ℕ
abbrev Memory := ℕ → Bool

def run : List Instruction → Memory → Memory
  | [],mem => mem
  | g::gs,mem => run gs (Function.update mem g.2.2 (nor (mem g.1) (mem g.2.1)))

def renamedWire (n base : ℕ) (input : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i<n then input ⟨i,h⟩ else base+(i-n)

def renamedInstruction (ρ : ℕ → ℕ) (g : Instruction) : Instruction :=
  (ρ g.1,ρ g.2.1,ρ g.2.2)

theorem renamed_output (n base : ℕ) (input : Fin n → ℕ)
    (hi : ∀ i,input i<base) (g : ℕ) (hg : n≤g) (i : ℕ) :
    renamedWire n base input i=renamedWire n base input g ↔ i=g := by
  unfold renamedWire
  simp only [show ¬ g<n by omega,↓reduceDIte]
  split_ifs with h
  · have hsmall := hi ⟨i,h⟩
    omega
  · omega

/-- Renaming permits shared input wires; only destination registers must
be fresh. It therefore applies to ripple carries and partial products. -/
theorem run_renamed (n base : ℕ) (input : Fin n → ℕ)
    (hi : ∀ i,input i<base) (gs : List Instruction)
    (hg : ∀ g∈gs,n≤g.2.2) (mem : Memory) (i : ℕ) :
    run (gs.map (renamedInstruction (renamedWire n base input))) mem
        (renamedWire n base input i)=
      run gs (fun j ↦ mem (renamedWire n base input j)) i := by
  induction gs generalizing mem with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,run]
    rw [ih (fun g h ↦ hg g (List.mem_cons_of_mem _ h))]
    congr 1
    funext j
    simp only [renamedInstruction]
    by_cases he : j=g.2.2
    · subst j
      simp only [Function.update_self]
    · have hne : renamedWire n base input j≠renamedWire n base input g.2.2 :=
        fun h ↦ he ((renamed_output n base input hi g.2.2
          (hg g (List.mem_cons_self)) j).mp h)
      simp only [Function.update_of_ne he,Function.update_of_ne hne]

def fullAdderCode : List Instruction :=
  fullAdder.zipIdx.map fun p ↦ (p.1.1,p.1.2,3+p.2)

theorem fullAdderCode_length : fullAdderCode.length=17 := by decide

theorem fullAdderCode_destinations : ∀ g∈fullAdderCode,3≤g.2.2 := by decide

set_option maxHeartbeats 1600000 in
-- Kernel reduction checks every gate and all eight full-adder input triples.
theorem fullAdderCode_correct (mem : Memory) :
    run fullAdderCode mem 12=Bool.xor (Bool.xor (mem 0) (mem 1)) (mem 2) ∧
      run fullAdderCode mem 19=((mem 0 && mem 1) || (mem 2 && Bool.xor (mem 0) (mem 1))) ∧
      (run fullAdderCode mem 12).toNat+2*(run fullAdderCode mem 19).toNat=
        (mem 0).toNat+(mem 1).toNat+(mem 2).toNat := by
  cases h0 : mem 0 <;> cases h1 : mem 1 <;> cases h2 : mem 2
  all_goals norm_num [fullAdderCode,fullAdder,run,Function.update_apply,nor,h0,h1,h2]

def emitFullAdder (base : ℕ) (input : Fin 3 → ℕ) : List Instruction :=
  fullAdderCode.map (renamedInstruction (renamedWire 3 base input))

theorem emitFullAdder_length (base : ℕ) (input : Fin 3 → ℕ) :
    (emitFullAdder base input).length=17 := by simp [emitFullAdder,fullAdderCode_length]

theorem emitFullAdder_correct (base : ℕ) (input : Fin 3 → ℕ)
    (hi : ∀ i,input i<base) (mem : Memory) :
    run (emitFullAdder base input) mem (base+9)=
        Bool.xor (Bool.xor (mem (input 0)) (mem (input 1))) (mem (input 2)) ∧
      run (emitFullAdder base input) mem (base+16)=
        ((mem (input 0) && mem (input 1)) ||
          (mem (input 2) && Bool.xor (mem (input 0)) (mem (input 1)))) ∧
      (run (emitFullAdder base input) mem (base+9)).toNat+
        2*(run (emitFullAdder base input) mem (base+16)).toNat=
          (mem (input 0)).toNat+(mem (input 1)).toNat+(mem (input 2)).toNat := by
  have hs := run_renamed 3 base input hi fullAdderCode fullAdderCode_destinations mem 12
  have hc := run_renamed 3 base input hi fullAdderCode fullAdderCode_destinations mem 19
  have hh := fullAdderCode_correct (fun j ↦ mem (renamedWire 3 base input j))
  rw [← hs,← hc] at hh
  simpa [emitFullAdder,renamedWire] using hh

end MindFormal.A695LogicPaper.BooleanArithmetic
