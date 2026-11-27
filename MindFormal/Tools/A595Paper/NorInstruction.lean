import MindFormal.Tools.A595Paper.FieldAccess

set_option linter.style.header false

namespace MindFormal.A595Paper

/-- Three unary fields in one instruction record, in operand/operand/
destination order. All hypotheses describe the literal paper encoding. -/
structure InstructionFields (data : ℤ → Atom) (pos : ℕ → ℤ) (R L : ℕ)
    (fieldPos : Fin 3 → ℤ) (address : Fin 3 → ℕ) : Prop where
  field : ∀ j, UnaryField data (fieldPos j) (address j)
  tag : ∀ j, data (fieldPos j) = .field
  address_bound : ∀ j, address j < R
  separated : ∀ j r, r < R → pos r + r + 1 < fieldPos j
  span : ∀ j, fieldPos j + address j + 2 ≤ L
  order01 : fieldPos 0 + 1 ≤ fieldPos 1
  order12 : fieldPos 1 + 1 ≤ fieldPos 2
  gap01 : ∀ z, fieldPos 0 + 1 ≤ z → z < fieldPos 1 → data z ≠ .field
  gap12 : ∀ z, fieldPos 1 + 1 ≤ z → z < fieldPos 2 → data z ≠ .field

/-- A complete NOR instruction performs its two actual unary searches,
retains the operand bits in finite control, performs the destination
search and literal write, and returns to instruction-marker maintenance. -/
theorem execute_instruction {data : ℤ → Atom} {pos : ℕ → ℤ} {R L : ℕ}
    {fieldPos : Fin 3 → ℤ} {address : Fin 3 → ℕ}
    (bank : RegisterChain data pos R) (fields : InstructionFields data pos R L fieldPos address)
    (current : Option ℤ) (hR : R ≤ L) (hpos : pos 0 = 4)
    (hbank : ∀ z, data z = .bank ↔ z = 3)
    (left right : Bool)
    (hleft : data (pos (address 0) + address 0 + 1) = .bit left)
    (hright : data (pos (address 1) + address 1 + 1) = .bit right) :
    ∃ n, n ≤ 60 * (L + 1)^3 ∧
      MachineRun norTable
        (norConfig data current none none (fieldPos 0) .activateFirst) n
        (norConfig (Function.update data (pos (address 2) + address 2 + 1)
          (.bit (!(left || right)))) current none none (fieldPos 2 - 1) .clearInstruction) := by
  have initial := activate_first data current (fieldPos 0) (fields.tag 0)
  obtain ⟨n1, hn1, first⟩ := bank.fetch_from_field current .first (by intro b h; cases h)
    (fields.field 0) (fields.address_bound 0) hR hpos hbank (fields.separated 0)
    (fields.span 0) left hleft
  simp only [accessReturn, afterSource, direction, ↓reduceIte] at first
  have next1 := next_field data current (fieldPos 0 + 1) (fieldPos 1) (.second left)
    (fields.tag 1) fields.order01 fields.gap01
  obtain ⟨n2, hn2, second⟩ := bank.fetch_from_field current (.second left)
    (by intro b h; cases h) (fields.field 1) (fields.address_bound 1) hR hpos hbank
    (fields.separated 1) (fields.span 1) right hright
  simp only [accessReturn, afterSource, direction, ↓reduceIte] at second
  have next2 := next_field data current (fieldPos 1 + 1) (fieldPos 2)
    (.store (!(left || right))) (fields.tag 2) fields.order12 fields.gap12
  obtain ⟨n3, hn3, write⟩ := bank.store_from_field current (fields.field 2)
    (fields.address_bound 2) hR hpos hbank (fields.separated 2) (fields.span 2) (!(left || right))
  have hz : 0 < R := Nat.zero_lt_of_lt (fields.address_bound 0)
  have hs0 := fields.separated 0 0 hz
  have hs1 := fields.separated 1 0 hz
  rw [hpos] at hs0 hs1
  have hspan1 := fields.span 1
  have hspan2 := fields.span 2
  have ho1 := fields.order01
  have ho2 := fields.order12
  have hd1 : ((fieldPos 1 - (fieldPos 0 + 1)).toNat : ℤ) =
      fieldPos 1 - (fieldPos 0 + 1) := Int.toNat_of_nonneg (by omega)
  have hd2 : ((fieldPos 2 - (fieldPos 1 + 1)).toNat : ℤ) =
      fieldPos 2 - (fieldPos 1 + 1) := Int.toNat_of_nonneg (by omega)
  have hb1 : (fieldPos 1 - (fieldPos 0 + 1)).toNat + 1 ≤ L + 1 := by omega
  have hb2 : (fieldPos 2 - (fieldPos 1 + 1)).toNat + 1 ≤ L + 1 := by omega
  refine ⟨_, ?_, ((((initial.append first).append next1).append second).append next2).append write⟩
  nlinarith [Nat.zero_le (L * L * L)]

end MindFormal.A595Paper
