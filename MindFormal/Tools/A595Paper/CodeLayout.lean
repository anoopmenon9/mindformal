import MindFormal.Tools.A595Paper.ReportFormat

set_option linter.style.header false

/-! Encoding interface for the fixed unary NOR control. Its fields are
local data, delimiter, address and span facts. None is an interpreter
correctness or successful-run assumption. The interpreter proofs derive
execution from these encoding facts; consumers construct their layout.
-/
namespace MindFormal.A595Paper

abbrev Registers := ℕ → Option Bool

def registerAtom : Option Bool → Atom
  | none => .blank
  | some bit => .bit bit

structure CodeLayout (R G L : ℕ) where
  reg : ℕ → ℤ
  instruction : ℕ → ℤ
  fieldPos : ℕ → Fin 3 → ℤ
  address : ℕ → Fin 3 → ℕ
  data : Registers → ℤ → Atom
  register_bound : R ≤ L
  register_zero : reg 0 = 4
  bank : ∀ memory, RegisterChain (data memory) reg R
  bank_unique : ∀ memory z, data memory z = .bank ↔ z = 3
  fields : ∀ memory g, g < G → InstructionFields (data memory) reg R L (fieldPos g) (address g)
  read : ∀ memory r, r < R → data memory (reg r + r + 1) = registerAtom (memory r)
  write : ∀ memory r, r < R → ∀ bit,
    Function.update (data memory) (reg r + r + 1) (.bit bit) =
      data (Function.update memory r (some bit))
  first_lower : 3 ≤ instruction 0
  first_gap : ∀ memory z, 3 ≤ z → z < instruction 0 → data memory z ≠ .instruction
  instruction_tag : ∀ memory g, g < G → data memory (instruction g) = .instruction
  first_field : ∀ g, g < G → fieldPos g 0 = instruction g + 1
  last_field_lower : ∀ g, g < G → instruction g ≤ fieldPos g 2 - 1
  instruction_order : ∀ g, g < G → instruction g + 1 ≤ instruction (g + 1)
  instruction_gap : ∀ memory g, g < G → ∀ z,
    instruction g + 1 ≤ z → z < instruction (g + 1) →
      data memory z ≠ .instruction ∧ data memory z ≠ .finish
  instruction_span : ∀ g, g ≤ G → instruction g ≤ L
  end_tag : ∀ memory, data memory (instruction G) = .finish
  last_field_upper : ∀ g, g < G → fieldPos g 2 ≤ instruction (g + 1) - 1
  last_field_gap : ∀ memory g, g < G → ∀ z,
    fieldPos g 2 < z → z ≤ instruction (g + 1) - 1 → data memory z ≠ .field

def CodeLayout.memoryAt {R G L : ℕ} (layout : CodeLayout R G L)
    (initial : Registers) : ℕ → Registers
  | 0 => initial
  | g + 1 =>
    let memory := layout.memoryAt initial g
    Function.update memory (layout.address g 2)
      (some (!((memory (layout.address g 0)).getD false ||
        (memory (layout.address g 1)).getD false)))

/-- Well-formed operands are already populated when an instruction is
reached in the ideal register recurrence. Topological code and populated
input registers imply this data property. It asserts no tape execution. -/
def CodeLayout.OperandsReady {R G L : ℕ} (layout : CodeLayout R G L)
    (initial : Registers) : Prop :=
  ∀ g < G, ∃ left right,
    layout.memoryAt initial g (layout.address g 0) = some left ∧
    layout.memoryAt initial g (layout.address g 1) = some right

theorem CodeLayout.instruction_run {R G L : ℕ} (layout : CodeLayout R G L)
    (initial : Registers) (ready : layout.OperandsReady initial) (g : ℕ) (hg : g < G) :
    ∃ n, n ≤ 60 * (L + 1)^3 ∧
      MachineRun norTable
        (norConfig (layout.data (layout.memoryAt initial g)) (some (layout.instruction g))
          none none (layout.fieldPos g 0) .activateFirst) n
        (norConfig (layout.data (layout.memoryAt initial (g + 1))) (some (layout.instruction g))
          none none (layout.fieldPos g 2 - 1) .clearInstruction) := by
  obtain ⟨left, right, hl, hr⟩ := ready g hg
  have fields := layout.fields (layout.memoryAt initial g) g hg
  obtain ⟨n, hn, run⟩ := execute_instruction (layout.bank _) fields
    (some (layout.instruction g)) layout.register_bound layout.register_zero
    (layout.bank_unique _) left right
    (by rw [layout.read _ _ (fields.address_bound 0), hl]; rfl)
    (by rw [layout.read _ _ (fields.address_bound 1), hr]; rfl)
  rw [layout.write _ _ (fields.address_bound 2)] at run
  refine ⟨n, hn, ?_⟩
  simpa only [CodeLayout.memoryAt, hl, hr, Option.getD_some] using run

end MindFormal.A595Paper
