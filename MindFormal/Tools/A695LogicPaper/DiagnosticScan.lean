import MindFormal.Tools.A695LogicPaper.FixedDeadline

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper RandomInput BooleanArithmetic
namespace Description
variable (D : Description)

/-- Start on a literal diagnostic bit, write that bit as the first
native act, and continue scanning the same unchanged paper. -/
def diagnosticTape (memory : Memory) (r : ℕ) : Tape Symbol :=
  (scanConfig (D.inputCells memory (fun _ ↦ false)) (D.slot r)).pack

theorem unmarked_cells (memory : Memory) (z : ℤ) :
    D.inputCells memory (fun _ ↦ false) z={atom:=D.data (some ∘ memory) z} := by
  unfold inputCells data
  split_ifs
  · rfl
  · cases D.recipe z.toNat <;> rfl

theorem diagnostic_mark (memory : Memory) (r : ℕ) (hr : r<D.registers) :
    (D.diagnosticTape memory r).view 1=bitGlyph (memory r) ∧
    (D.diagnosticTape memory r).apply (.write 1 (bitGlyph (memory r)))=
      D.diagnosticTape memory r := by
  have hh := D.inputCells_slot memory (fun _ ↦ false) r hr
  change _ ∧ _
  have hv : (D.diagnosticTape memory r).view 1=bitGlyph (memory r) := by
    simp [diagnosticTape,Configuration.pack,Tape.view,offset,scanConfig,bitGlyph,hh]
  refine ⟨hv,?_⟩
  rw [← hv]
  simp only [Tape.apply,Tape.view,Function.update_eq_self]

/-- All earlier inputs were literal prepared bits. Skipping their scan
changes no memory; forward and return scans still enter ordinary control. -/
theorem execute_diagnostic_input (u : ℕ → Bool) (offset : ℕ) (memory : Memory)
    (r : ℕ) (hr : r<D.registers) (hcode : 0<D.instructions) :
    let z:=D.slot r
    let count:=scanCost (D.inputCells memory (fun _ ↦ false)) z (D.begin-z).toNat+
      5*(D.begin-4)+15
    execute u offset count (D.diagnosticTape memory r)=
      (config (fun z ↦ {atom:=D.data (some ∘ memory) z})
        3 (.compute .findInstruction)).pack := by
  dsimp only
  let f:=D.inputCells memory (fun _ ↦ false)
  let z:=D.slot r
  have hz := D.slot_bounds r hr
  have hgap : ∀ k : ℕ,k<(D.begin-z).toNat → (f (z+k)).atom≠.instruction := by
    intro k hk
    rw [D.inputCells_atom]
    apply D.first_gap
    · dsimp [z] at *; omega
    · change z+k<(D.instructionNat 0 : ℤ)
      simp only [instructionNat,Nat.mul_zero,Nat.add_zero]
      omega
  have hm : Markers f := by
    intro w hw
    change (D.inputCells memory (fun _ ↦ false) w).candidate=true at hw
    rw [D.unmarked_cells memory w] at hw
    cases hw
  have hf := execute_forward u offset (D.begin-z).toNat f z hm hgap
  have hs : scanData u offset (D.begin-z).toNat f z=f := by
    funext w
    apply scanData_unmarked u offset _ f z w
    change (D.inputCells memory (fun _ ↦ false) w).candidate=false
    rw [D.unmarked_cells]
  have he : z+((D.begin-z).toNat : ℤ)=(D.begin : ℤ) := by omega
  rw [he,hs] at hf
  have hclean : f=(fun z ↦ ({atom:=D.data (some ∘ memory) z} : Cell)) := by
    funext w
    exact D.unmarked_cells memory w
  have hconfig : (scanConfig f (D.begin : ℤ)).pack=
      (scanConfig (fun z ↦ {atom:=D.data (some ∘ memory) z}) D.begin).pack := by
    rw [hclean]
  rw [hconfig] at hf
  let clean:=fun z ↦ ({atom:=D.data (some ∘ memory) z} : Cell)
  have hb : ∀ w,(clean w).atom=.bank ↔ w=3 := D.data_bank _
  have hbegin : 4 ≤ D.begin := by dsimp [begin];omega
  have hi : (clean (4+((D.begin-4 : ℕ) : ℤ))).atom=.instruction := by
    have he' : (4 : ℤ)+((D.begin-4 : ℕ) : ℤ)=D.instruction 0 := by
      simp only [instruction,instructionNat,Nat.mul_zero,Nat.add_zero]
      omega
    change D.data _ (4+((D.begin-4 : ℕ) : ℤ))=.instruction
    rw [he']
    exact D.instruction_tag _ 0 hcode
  have hh := execute_return u (offset+scanCost f z (D.begin-z).toNat)
    clean (D.begin-4) hb hi
  have he' : (4 : ℤ)+((D.begin-4 : ℕ) : ℤ)=(D.begin : ℤ) := by omega
  rw [he'] at hh
  rw [Nat.add_assoc,RandomInput.execute_append]
  change execute u (offset+scanCost f z (D.begin-z).toNat) (5*(D.begin-4)+15)
    (execute u offset (scanCost f z (D.begin-z).toNat) (scanConfig f z).pack)=_
  rw [hf]
  exact hh

end Description
end MindFormal.A695LogicPaper.GenericPaper
