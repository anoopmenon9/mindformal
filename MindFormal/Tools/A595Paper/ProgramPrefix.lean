import MindFormal.Tools.A595Paper.CodeLayout

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem CodeLayout.instruction_lower {R G L : ℕ} (layout : CodeLayout R G L)
    (g : ℕ) (hg : g ≤ G) : 3 ≤ layout.instruction g := by
  induction g with
  | zero => exact layout.first_lower
  | succ g ih =>
    have hprev := ih (by omega)
    have hnext := layout.instruction_order g (by omega)
    omega

theorem CodeLayout.next_instruction {R G L : ℕ} (layout : CodeLayout R G L)
    (initial : Registers) (ready : layout.OperandsReady initial) (g : ℕ) (hg : g + 1 < G) :
    ∃ n, n ≤ 70 * (L + 1)^3 ∧
      MachineRun norTable
        (norConfig (layout.data (layout.memoryAt initial g)) (some (layout.instruction g))
          none none (layout.fieldPos g 0) .activateFirst) n
        (norConfig (layout.data (layout.memoryAt initial (g + 1)))
          (some (layout.instruction (g + 1))) none none
          (layout.fieldPos (g + 1) 0) .activateFirst) := by
  have hgg : g < G := by omega
  obtain ⟨n, hn, run⟩ := layout.instruction_run initial ready g hgg
  have clear := clear_instruction (layout.data (layout.memoryAt initial (g + 1)))
    (layout.instruction g) (layout.fieldPos g 2 - 1) (layout.last_field_lower g hgg)
  have advance := advance_instruction (layout.data (layout.memoryAt initial (g + 1)))
    (layout.instruction g + 1) (layout.instruction (g + 1)) (layout.instruction_order g hgg)
    (layout.instruction_tag _ (g + 1) hg) (layout.instruction_gap _ g hgg)
  rw [← layout.first_field (g + 1) hg] at advance
  have hil := layout.instruction_lower g hgg.le
  have his := layout.instruction_span (g + 1) hg.le
  have hfs := (layout.fields (layout.memoryAt initial g) g hgg).span 2
  have hfl := layout.last_field_lower g hgg
  have hio := layout.instruction_order g hgg
  have hd1 : ((layout.fieldPos g 2 - 1 - layout.instruction g).toNat : ℤ) =
      layout.fieldPos g 2 - 1 - layout.instruction g := Int.toNat_of_nonneg (by omega)
  have hd2 : ((layout.instruction (g + 1) - (layout.instruction g + 1)).toNat : ℤ) =
      layout.instruction (g + 1) - (layout.instruction g + 1) := Int.toNat_of_nonneg (by omega)
  have hb1 : (layout.fieldPos g 2 - 1 - layout.instruction g).toNat + 1 ≤ L + 1 := by omega
  have hb2 : (layout.instruction (g + 1) - (layout.instruction g + 1)).toNat + 1 ≤ L + 1 := by
    omega
  refine ⟨_, ?_, (run.append clear).append advance⟩
  nlinarith [Nat.zero_le (L * L * L)]

theorem CodeLayout.program_prefix {R G L : ℕ} (layout : CodeLayout R G L)
    (initial : Registers) (ready : layout.OperandsReady initial) (g : ℕ) (hg : g < G) :
    ∃ n, n ≤ L + 1 + g * (70 * (L + 1)^3) ∧
      MachineRun norTable
        (norConfig (layout.data initial) none none none 3 .findInstruction) n
        (norConfig (layout.data (layout.memoryAt initial g)) (some (layout.instruction g))
          none none (layout.fieldPos g 0) .activateFirst) := by
  induction g with
  | zero =>
    have run := find_first_instruction (layout.data initial) (layout.instruction 0)
      layout.first_lower (layout.instruction_tag initial 0 hg) (layout.first_gap initial)
    rw [← layout.first_field 0 hg] at run
    have hlo := layout.first_lower
    have hhi := layout.instruction_span 0 (by omega)
    have hd : ((layout.instruction 0 - 3).toNat : ℤ) = layout.instruction 0 - 3 :=
      Int.toNat_of_nonneg (by omega)
    exact ⟨_, by omega, run⟩
  | succ g ih =>
    obtain ⟨n, hn, run⟩ := ih (by omega)
    obtain ⟨j, hj, next⟩ := layout.next_instruction initial ready g hg
    refine ⟨_, ?_, run.append next⟩
    nlinarith

end MindFormal.A595Paper
