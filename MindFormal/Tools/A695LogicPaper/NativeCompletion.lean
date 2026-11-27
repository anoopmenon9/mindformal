import MindFormal.Tools.A695LogicPaper.InputSchedule
import MindFormal.Tools.A695LogicPaper.DonePadding
import MindFormal.Tools.A695LogicPaper.CodeExecution

set_option linter.style.header false
set_option linter.style.whitespace false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper BooleanArithmetic RandomInput
namespace Program
variable (P : Program)

def initialRandomTape (memory marked : ℕ → Bool) : Tape Symbol :=
  (scanConfig (P.description.inputCells memory marked) 3).pack

def completedTape (memory : Memory) (bit : Bool) : Tape Symbol :=
  doneTape ((norConfig (reportData (P.description.data (some ∘ memory)) bit)
    none none none 1 .halt).mapControl State.compute)

/-- Input Draws, return scans, every NOR address search and the completion
command form one native execution on the same persistent paper. -/
theorem complete_random (u : ℕ → Bool) (offset : ℕ) (memory marked : ℕ → Bool)
    (hzero : marked 0=false) (hcode : 0<P.code.length) :
    let D := P.description
    let f := D.inputCells memory marked
    let filled := D.scannedMemory u offset memory marked
    ∃ n bit,
      n≤ scanCost f 3 (D.begin-3)+5*(D.begin-4)+15+
        594*(P.code.length+2)*(D.span+1)^3+1 ∧
      run P.code filled (P.address (P.code.length-1) 2)=bit ∧
      execute u offset n (P.initialRandomTape memory marked)=
        P.completedTape (run P.code filled) bit ∧
      drawVisits u offset n (P.initialRandomTape memory marked)=
        markerCount f 3 (D.begin-3) := by
  dsimp only
  let D := P.description
  let f := D.inputCells memory marked
  let filled := D.scannedMemory u offset memory marked
  let t := scanCost f 3 (D.begin-3)+5*(D.begin-4)+15
  have hi := D.execute_input u offset memory marked hzero hcode
  obtain ⟨n,bit,hn,hbit,hrun⟩ := P.complete filled hcode
  obtain ⟨j,_,hj,hjr⟩ := compile_compute hrun
  let final := norConfig (reportData (D.data (some ∘ run P.code filled)) bit)
    none none none 1 .halt
  have hhalt : norTable final.control (final.tape.cells final.tape.head)=none := rfl
  have hlast := hjr.append (compile_compute_halt final hhalt)
  have hstart : (Configuration.mapControl State.compute
      (norConfig (D.data (some ∘ filled)) none none none 3 .findInstruction)).pack=
        (config (fun z ↦ {atom := D.data (some ∘ filled) z})
          3 (.compute .findInstruction)).pack := by
    have he : paperCells (D.data (some ∘ filled)) none none none=
        (fun z ↦ ({atom := D.data (some ∘ filled) z} : Cell)) := by
      funext z
      simp only [paperCells,markedAt,reduceCtorEq,decide_false]
    change (Configuration.mk (Tape.mk (paperCells (D.data (some ∘ filled))
      none none none) 3) (State.compute .findInstruction)).pack=_
    rw [he]
    rfl
  have hex : execute u offset (t+(j+1)) (P.initialRandomTape memory marked)=
      P.completedTape (run P.code filled) bit := by
    rw [RandomInput.execute_append]
    change execute u (offset+t) (j+1) (execute u offset t
      (scanConfig f 3).pack)=_
    rw [hi]
    rw [← hstart]
    exact execute_ordinary u (offset+t) hlast
  refine ⟨t+(j+1),bit,?_,hbit,hex,?_⟩
  · have arithmetic : ∀ a b k l : ℕ,k≤99*(a+2)*(b+1)^3 → l≤6*k →
        l≤594*(a+2)*(b+1)^3 := by
      intro a b k l hk hl
      nlinarith
    have hcap := arithmetic P.code.length D.span n j hn hj
    simpa only [t,Nat.add_assoc] using
      Nat.add_le_add_left (Nat.add_le_add_right hcap 1) t
  · have hgap : ∀ k : ℕ,k<D.begin-3 → (f (3+k)).atom≠.instruction := by
      intro k hk
      rw [Description.inputCells_atom]
      apply D.first_gap
      · omega
      · change (3 : ℤ)+k<(D.instructionNat 0 : ℤ)
        simp only [Description.instructionNat,Nat.mul_zero,Nat.add_zero]
        omega
    have hforward := execute_forward u offset (D.begin-3) f 3
      (D.inputCells_markers memory marked hzero) hgap
    have hbegin : 4≤D.begin := by dsimp [D,Description.begin]; omega
    have he : (3 : ℤ)+((D.begin-3 : ℕ) : ℤ)=D.begin := by omega
    rw [he,D.scanData_complete] at hforward
    let clean := fun z ↦ ({atom := D.data (some ∘ filled) z} : Cell)
    have hb : ∀ z,(clean z).atom=.bank ↔ z=3 := D.data_bank _
    have htag : (clean (4+((D.begin-4 : ℕ) : ℤ))).atom=.instruction := by
      have he' : (4 : ℤ)+((D.begin-4 : ℕ) : ℤ)=D.instruction 0 := by
        simp only [Description.instruction,Description.instructionNat,Nat.mul_zero,Nat.add_zero]
        omega
      change D.data _ (4+((D.begin-4 : ℕ) : ℤ))=.instruction
      rw [he']
      exact D.instruction_tag _ 0 hcode
    have hreturn := return_run clean (D.begin-4) hb htag
    have hp : (4 : ℤ)+((D.begin-4 : ℕ) : ℤ)=D.begin := by omega
    rw [hp] at hreturn
    have htape : (config clean 3 (.compute .findInstruction)).pack=
        (Configuration.mapControl State.compute
          (norConfig (D.data (some ∘ filled)) none none none 3 .findInstruction)).pack :=
      hstart.symm
    rw [htape] at hreturn
    have htail := hreturn.append hlast
    change drawVisits u offset ((scanCost f 3 (D.begin-3)+
      5*(D.begin-4)+15)+(j+1)) (scanConfig f 3).pack=_
    rw [show (scanCost f 3 (D.begin-3)+5*(D.begin-4)+15)+(j+1)=
      scanCost f 3 (D.begin-3)+((5*(D.begin-4)+15)+(j+1)) by omega]
    rw [drawVisits_append,drawVisits_forward u offset _ f 3
      (D.inputCells_markers memory marked hzero) hgap,hforward]
    change markerCount f 3 (D.begin-3)+
      drawVisits u (offset+scanCost f 3 (D.begin-3))
        (5*(D.begin-4)+15+(j+1)) (scanConfig clean D.begin).pack=
          markerCount f 3 (D.begin-3)
    rw [drawVisits_ordinary u _ htail,Nat.add_zero]

end Program
end MindFormal.A695LogicPaper.GenericPaper
