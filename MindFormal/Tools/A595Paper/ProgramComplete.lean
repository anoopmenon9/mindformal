import MindFormal.Tools.A595Paper.ProgramPrefix

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem CodeLayout.last_instruction {R g L : ℕ} (layout : CodeLayout R (g + 1) L)
    (initial : Registers) (ready : layout.OperandsReady initial) :
    ∃ n bit, n ≤ 90 * (L + 1)^3 ∧
      layout.memoryAt initial (g + 1) (layout.address g 2) = some bit ∧
      MachineRun norTable
        (norConfig (layout.data (layout.memoryAt initial g)) (some (layout.instruction g))
          none none (layout.fieldPos g 0) .activateFirst) n
        (norConfig (reportData (layout.data (layout.memoryAt initial (g + 1))) bit)
          none none none 1 .halt) := by
  have hg : g < g + 1 := by omega
  let memory := layout.memoryAt initial (g + 1)
  let data := layout.data memory
  let bit := !((layout.memoryAt initial g (layout.address g 0)).getD false ||
    (layout.memoryAt initial g (layout.address g 1)).getD false)
  have hbit : memory (layout.address g 2) = some bit := by
    simp [memory, CodeLayout.memoryAt, bit]
  obtain ⟨n, hn, run⟩ := layout.instruction_run initial ready g hg
  have clear := clear_instruction data (layout.instruction g) (layout.fieldPos g 2 - 1)
    (layout.last_field_lower g hg)
  have advance := advance_to_end data (layout.instruction g + 1) (layout.instruction (g + 1))
    (layout.instruction_order g hg) (layout.end_tag memory) (layout.instruction_gap memory g hg)
  have fields := layout.fields memory g hg
  have locate := locate_last_field data (layout.instruction (g + 1) - 1) (layout.fieldPos g 2)
    (layout.last_field_upper g hg) (fields.tag 2) (layout.last_field_gap memory g hg)
  obtain ⟨j, hj, fetch⟩ := (layout.bank memory).fetch_from_field none .answer
    (by intro b h; cases h) (fields.field 2) (fields.address_bound 2)
    layout.register_bound layout.register_zero (layout.bank_unique memory)
    (fields.separated 2) (fields.span 2) bit
    (by rw [layout.read _ _ (fields.address_bound 2), hbit]; rfl)
  simp only [accessReturn, afterSource, direction] at fetch
  have hz : 0 < R := Nat.zero_lt_of_lt (fields.address_bound 2)
  have hsep0 := fields.separated 2 0 hz
  rw [layout.register_zero] at hsep0
  have format := format_report data bit (layout.fieldPos g 2 - 1) (by omega)
    (layout.bank_unique memory)
  have hil := layout.instruction_lower g hg.le
  have his := layout.instruction_span (g + 1) le_rfl
  have hfs := fields.span 2
  have hfl := layout.last_field_lower g hg
  have hfu := layout.last_field_upper g hg
  have hio := layout.instruction_order g hg
  have hd1 : ((layout.fieldPos g 2 - 1 - layout.instruction g).toNat : ℤ) =
      layout.fieldPos g 2 - 1 - layout.instruction g := Int.toNat_of_nonneg (by omega)
  have hd2 : ((layout.instruction (g + 1) - (layout.instruction g + 1)).toNat : ℤ) =
      layout.instruction (g + 1) - (layout.instruction g + 1) := Int.toNat_of_nonneg (by omega)
  have hd3 : ((layout.instruction (g + 1) - 1 - layout.fieldPos g 2).toNat : ℤ) =
      layout.instruction (g + 1) - 1 - layout.fieldPos g 2 := Int.toNat_of_nonneg (by omega)
  have hd4 : ((layout.fieldPos g 2 - 1 - 3).toNat : ℤ) =
      layout.fieldPos g 2 - 1 - 3 := Int.toNat_of_nonneg (by omega)
  have hb1 : (layout.fieldPos g 2 - 1 - layout.instruction g).toNat + 1 ≤ L + 1 := by omega
  have hb2 : (layout.instruction (g + 1) - (layout.instruction g + 1)).toNat + 1 ≤ L + 1 := by
    omega
  have hb3 : (layout.instruction (g + 1) - 1 - layout.fieldPos g 2).toNat + 1 ≤ L + 1 := by
    omega
  have hb4 : (layout.fieldPos g 2 - 1 - 3).toNat + 4 ≤ L + 4 := by omega
  have finished := ((((run.append clear).append advance).append locate).append fetch).append format
  refine ⟨_, bit, ?_, hbit, finished⟩
  nlinarith [Nat.zero_le (L * L * L)]

/-- Complete counted execution of a represented NOR program, including
initial instruction search, every operand/destination search, instruction
advance, the final output search, and canonical report formatting. -/
theorem CodeLayout.complete_program {R g L : ℕ} (layout : CodeLayout R (g + 1) L)
    (initial : Registers) (ready : layout.OperandsReady initial) :
    ∃ n bit, n ≤ 99 * (g + 1 + 2) * (L + 1)^3 ∧
      layout.memoryAt initial (g + 1) (layout.address g 2) = some bit ∧
      MachineRun norTable (norConfig (layout.data initial) none none none 3 .findInstruction) n
        (norConfig (reportData (layout.data (layout.memoryAt initial (g + 1))) bit)
          none none none 1 .halt) := by
  obtain ⟨n, hn, preRun⟩ := layout.program_prefix initial ready g (by omega)
  obtain ⟨j, bit, hj, hb, finish⟩ := layout.last_instruction initial ready
  refine ⟨_, bit, ?_, hb, preRun.append finish⟩
  nlinarith [Nat.zero_le (g * (L + 1)^3), Nat.zero_le (L * L * L)]

end MindFormal.A595Paper
