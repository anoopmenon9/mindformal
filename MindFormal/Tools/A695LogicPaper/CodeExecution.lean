import MindFormal.Tools.A695LogicPaper.GenericLayout
import MindFormal.Tools.A695LogicPaper.RippleArithmetic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper BooleanArithmetic

/-- A represented program carries addresses and their finite bounds only.
Its result and execution are proved rather than supplied. -/
structure Program where
  registers : ℕ
  positive : 0<registers
  code : List Instruction
  bounded : ∀ g∈code,g.1<registers ∧ g.2.1<registers ∧ g.2.2<registers

namespace Program
variable (P : Program)

def instruction (g : ℕ) : Instruction := P.code[g]?.getD (0,0,0)

def address (g : ℕ) : Fin 3 → ℕ :=
  ![(P.instruction g).1,(P.instruction g).2.1,(P.instruction g).2.2]

def description : Description where
  registers := P.registers
  instructions := P.code.length
  positive := P.positive
  address := P.address
  bounded := by
    intro g hg j
    have hb := P.bounded P.code[g] (List.getElem_mem hg)
    have he : P.instruction g=P.code[g] := by simp [instruction,List.getElem?_eq_getElem hg]
    fin_cases j <;> simp [address,he,hb]

theorem instruction_at (g : ℕ) (hg : g<P.code.length) :
    P.instruction g=P.code[g] := by simp [instruction,List.getElem?_eq_getElem hg]

/-- The interpreter's register recurrence is the actual sequential NOR
execution, with every initially represented register populated. -/
theorem memoryAt (mem : Memory) (k : ℕ) (hk : k≤P.code.length) :
    P.description.layout.memoryAt (fun r ↦ some (mem r)) k=
      (fun r ↦ some (run (P.code.take k) mem r)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkl : k<P.code.length := by omega
    rw [CodeLayout.memoryAt,ih (by omega),List.take_succ_eq_append_getElem hkl,run_append]
    have ha : P.description.layout.address k=P.address k := rfl
    rw [ha]
    funext r
    by_cases hr : r=P.code[k].2.2
    · subst r
      simp [address,P.instruction_at k hkl,run,Function.update_apply,A630PaperPrograms.nor]
    · simp [address,P.instruction_at k hkl,run,A630PaperPrograms.nor,hr]

theorem operands_ready (mem : Memory) :
    P.description.layout.OperandsReady (fun r ↦ some (mem r)) := by
  intro g hg
  rw [P.memoryAt mem g (by exact Nat.le_of_lt hg)]
  exact ⟨_,_,rfl,rfl⟩

theorem complete_layout {R G L : ℕ} (layout : CodeLayout R G L)
    (initial : Registers) (ready : layout.OperandsReady initial) (hG : 0<G) :
    ∃ n bit,n≤99*(G+2)*(L+1)^3 ∧
      layout.memoryAt initial G (layout.address (G-1) 2)=some bit ∧
      MachineRun norTable (norConfig (layout.data initial) none none none 3 .findInstruction) n
        (norConfig (reportData (layout.data (layout.memoryAt initial G)) bit)
          none none none 1 .halt) := by
  cases G with
  | zero => omega
  | succ g => simpa only [Nat.add_sub_cancel] using layout.complete_program initial ready

/-- Literal native-control execution for any nonempty finite NOR program.
This includes the operand/destination scans and canonical output report. -/
theorem complete (mem : Memory) (hcode : 0<P.code.length) :
    ∃ n bit,n≤99*(P.code.length+2)*(P.description.span+1)^3 ∧
      run P.code mem (P.address (P.code.length-1) 2)=bit ∧
      MachineRun norTable
        (norConfig (P.description.data (fun r ↦ some (mem r))) none none none 3 .findInstruction) n
        (norConfig (reportData (P.description.data (fun r ↦ some (run P.code mem r))) bit)
          none none none 1 .halt) := by
  obtain ⟨n,bit,hn,hb,hh⟩ := complete_layout P.description.layout
    (fun r ↦ some (mem r)) (P.operands_ready mem) hcode
  have hm := P.memoryAt mem P.code.length le_rfl
  simp only [List.take_length] at hm
  refine ⟨n,bit,hn,?_,?_⟩
  · change P.description.layout.memoryAt (fun r ↦ some (mem r)) P.code.length
      (P.address (P.code.length-1) 2)=some bit at hb
    rw [hm] at hb
    exact Option.some.inj hb
  · change MachineRun norTable
      (norConfig (P.description.data (fun r ↦ some (mem r))) none none none 3 .findInstruction) n
      (norConfig (reportData (P.description.data
        (P.description.layout.memoryAt (fun r ↦ some (mem r)) P.code.length)) bit)
        none none none 1 .halt) at hh
    rw [hm] at hh
    exact hh

end Program
end MindFormal.A695LogicPaper.GenericPaper
