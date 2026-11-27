import MindFormal.Tools.A695LogicPaper.ScanCompletion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper RandomInput
namespace Description
variable (D : Description)

theorem inputCells_atom (memory marked : ℕ → Bool) (z : ℤ) :
    (D.inputCells memory marked z).atom=
      D.data (fun r ↦ if marked r then none else some (memory r)) z := by
  unfold inputCells data
  split_ifs
  · rfl
  · cases D.recipe z.toNat with
    | literal atom => rfl
    | register r => cases hm : marked r <;> simp [Recipe.input,Recipe.read,hm,registerAtom]

/-- Forward input, return to the same bank, and entry into the fixed
computing control are one continuous execution. -/
theorem execute_input (u : ℕ → Bool) (offset : ℕ) (memory marked : ℕ → Bool)
    (hzero : marked 0=false) (hcode : 0<D.instructions) :
    let filled := D.scannedMemory u offset memory marked
    execute u offset (scanCost (D.inputCells memory marked) 3 (D.begin-3)+
      5*(D.begin-4)+15) (scanConfig (D.inputCells memory marked) 3).pack=
        (config (fun z ↦ {atom := D.data (some ∘ filled) z})
          3 (.compute .findInstruction)).pack := by
  dsimp only
  let f := D.inputCells memory marked
  let output := fun z ↦
    ({atom := D.data (some ∘ D.scannedMemory u offset memory marked) z} : Cell)
  have hbegin : 4≤D.begin := by dsimp [begin]; omega
  have hgap : ∀ k : ℕ,k<D.begin-3 → (f (3+k)).atom≠.instruction := by
    intro k hk
    rw [inputCells_atom]
    apply D.first_gap
    · omega
    · change (3 : ℤ)+k<(D.instructionNat 0 : ℤ)
      simp only [instructionNat,Nat.mul_zero,Nat.add_zero]
      omega
  have hf := execute_forward u offset (D.begin-3) f 3
    (D.inputCells_markers memory marked hzero) hgap
  have he : (3 : ℤ)+((D.begin-3 : ℕ) : ℤ)=(D.begin : ℤ) := by omega
  rw [he,D.scanData_complete] at hf
  have hb : ∀ z,(output z).atom=.bank ↔ z=3 := D.data_bank _
  have hi : (output (4+((D.begin-4 : ℕ) : ℤ))).atom=.instruction := by
    have he' : (4 : ℤ)+((D.begin-4 : ℕ) : ℤ)=D.instruction 0 := by
      simp only [instruction,instructionNat,Nat.mul_zero,Nat.add_zero]
      omega
    change D.data _ (4+((D.begin-4 : ℕ) : ℤ))=.instruction
    rw [he']
    exact D.instruction_tag _ 0 hcode
  have hr := execute_return u (offset+scanCost f 3 (D.begin-3)) output (D.begin-4) hb hi
  have he' : (4 : ℤ)+((D.begin-4 : ℕ) : ℤ)=(D.begin : ℤ) := by omega
  rw [he'] at hr
  rw [Nat.add_assoc,RandomInput.execute_append,hf]
  exact hr

def inputTime (f : ℤ → Cell) (r : ℕ) : ℕ := scanCost f 3 (D.slot r-3).toNat

theorem inputTime_strictMono (f : ℤ → Cell) : StrictMono (D.inputTime f) := by
  intro r s hrs
  have hp := D.slot_strictMono hrs
  have hr : 4≤D.slot r := by
    have hh : 4≤D.regNat r+r+1 := by dsimp [regNat]; omega
    change (4 : ℤ)≤(D.regNat r : ℤ)+(r : ℤ)+1
    exact_mod_cast hh
  have hk : (D.slot r-3).toNat<(D.slot s-3).toNat := by omega
  let a := (D.slot r-3).toNat
  let b := (D.slot s-3).toNat-a
  have hb : 0<b := by dsimp [a,b]; omega
  have hab : (D.slot s-3).toNat=a+b := by dsimp [a,b]; omega
  have hh := (scanCost_bounds f (3+a) b).1
  unfold inputTime
  rw [hab,scanCost_append]
  change scanCost f 3 a<scanCost f 3 a+scanCost f (3+a) b
  omega

/-- Native address scans insert ordinary work between successive draws.
They preserve the strict information order required by the fresh-bit proof. -/
theorem inputTime_next (f : ℤ → Cell) (offset k : ℕ) :
    (offset+D.inputTime f (k+1))+1≤offset+D.inputTime f (k+2) := by
  have hh := D.inputTime_strictMono f (show k+1<k+2 by omega)
  omega

end Description
end MindFormal.A695LogicPaper.GenericPaper
