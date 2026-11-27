import MindFormal.Chapters.Ch10.A595Paper.EncodingGaps

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem fixed_instruction_fields (memory : Registers) (g : ℕ) (hg : g < 197) :
    InstructionFields (fixedData memory) fixedReg 208 168620 (fixedField g) (fixedAddress g) := by
  refine ⟨fun j ↦ fixed_field memory g j hg, fun j ↦ fixed_field_tag memory g j hg,
    fun j ↦ fixed_address_bound g j hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j r hr
    have hj := j.isLt
    dsimp [fixedReg, fixedField, fixedInstruction]
    omega
  · intro j
    have ha := fixed_address_bound g j hg
    have hj := j.isLt
    dsimp [fixedField, fixedInstruction]
    omega
  · norm_num [fixedField]
  · norm_num [fixedField]
  · intro z hz hlo
    apply fixed_field_interior memory g 0 hg z (by omega)
    dsimp [fixedField] at *
    norm_num at *
    omega
  · intro z hz hlo
    apply fixed_field_interior memory g 1 hg z (by omega)
    dsimp [fixedField] at *
    norm_num at *
    omega

/-- The actual printed program, unary register layout, and exact resource
constants instantiate every local data condition of the shared interpreter. -/
def fixedLayout : CodeLayout 208 197 168620 where
  reg := fixedReg
  instruction := fixedInstruction
  fieldPos := fixedField
  address := fixedAddress
  data := fixedData
  register_bound := by omega
  register_zero := by norm_num [fixedReg]
  bank := fixed_register_chain
  bank_unique := fixedData_bank
  fields := fixed_instruction_fields
  read := fixed_register_read
  write := fixedData_write
  first_lower := by norm_num [fixedInstruction]
  first_gap := fixed_first_gap
  instruction_tag := fixed_instruction_tag
  first_field := by intro g hg; norm_num [fixedField]
  last_field_lower := by intro g hg; norm_num [fixedField]; omega
  instruction_order := by intro g hg; dsimp [fixedInstruction]; omega
  instruction_gap := fixed_instruction_gap
  instruction_span := by intro g hg; dsimp [fixedInstruction]; omega
  end_tag := fixed_end_tag
  last_field_upper := by intro g hg; norm_num [fixedField, fixedInstruction]; omega
  last_field_gap := fixed_last_field_gap

theorem fixed_output_address : fixedLayout.address 196 2 = 207 := rfl

theorem fixed_program_size : 208 * (208 + 4) + 197 * (3 * 208 + 8) + 9 + 1 + 10 = 168620 := by
  norm_num

theorem fixed_encoding_blank_outside (memory : Registers) (z : ℤ)
    (hz : z < 0 ∨ 168620 ≤ z) : fixedData memory z = .blank := by
  rcases hz with hn | hp
  · simp only [fixedData, hn, ↓reduceIte]
  · have hn : ¬ z < 0 := by omega
    have h0 : ¬ z.toNat < 3 := by omega
    have h3 : z.toNat ≠ 3 := by omega
    have hr : ¬ z.toNat < 44100 := by omega
    have hi : ¬ z.toNat < 168604 := by omega
    have he : z.toNat ≠ 168604 := by omega
    simp only [fixedData, hn, ↓reduceIte, fixedRecipe, h0, h3, hr, hi, he, CellRecipe.read]

end MindFormal.A595Paper
