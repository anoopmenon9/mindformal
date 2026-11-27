import MindFormal.Tools.A695LogicPaper.CodeExecution
import MindFormal.Tools.A595Paper.HaltedPaper

set_option linter.style.header false

/-! CR0.7–CR0.8 for every represented NOR program. The program is literal
unary paper: one record per register (its address and bit) and one record
per gate (its two source addresses and its destination). The one fixed
finite interpreter scans candidate records, compares unary addresses mark by
mark, reads two bits, writes their NOR, advances its instruction marker,
searches the output and formats the canonical report; every tape transition
compiles to five or six literal local commands, and completion is one more.
The interpreter is not given the program, its result or any address. -/
namespace MindFormal.A799PaperRepertoire
open A595Paper A695LogicPaper.GenericPaper A695LogicPaper.BooleanArithmetic

/-- The represented program's initial paper, viewed at the bank delimiter. -/
def programPaper (P : Program) (mem : Memory) : Tape (Glyph NorState Cell) :=
  ⟨fun z ↦ (paperCells (P.description.data (some ∘ mem)) none none none z, .blank), 3⟩

/-- The common prepared start command: mark the bank delimiter Ready. -/
def programStart : Command (Glyph NorState Cell) :=
  .write 1 ({atom := .bank}, .ready .findInstruction)

/-- The one fixed finite local table of the NOR interpreter. -/
def programTable : View (Glyph NorState Cell) → Command (Glyph NorState Cell) :=
  localTable norTable

/-- CR0.7's printed span for `R` registers, `G` gates, `din` inputs and
`dout` outputs. -/
def printedSpan (R G din dout : ℕ) : ℕ := R * (R + 4) + G * (3 * R + 8) + din + dout + 10

/-- CR0.8's native-operation cap `𝖩(G, 𝖫)`. -/
def operationCap (G L : ℕ) : ℕ := 600 * (G + 2) * (L + 1) ^ 3 + 2

theorem program_initialization (P : Program) (mem : Memory) :
    (programPaper P mem).apply programStart =
      (norConfig (P.description.data (some ∘ mem)) none none none 3 .findInstruction).pack := by
  apply tape_ext
  · funext z
    by_cases hz : z = 3
    · subst z
      simp [programPaper, programStart, Tape.apply, Configuration.pack, paperCells, markedAt,
        (P.description.data_bank (some ∘ mem) 3).2 rfl]
    · simp [programPaper, programStart, Tape.apply, Configuration.pack, hz]
  · rfl

/-- The represented layout's span is within CR0.7's printed span whenever
the program has an input or output register. -/
theorem span_le_printed (P : Program) (din dout : ℕ) (hd : 1 ≤ din + dout) :
    P.description.span ≤ printedSpan P.registers P.code.length din dout := by
  rw [P.description.encoding_size]
  change P.registers * (P.registers + 4) + P.code.length * (3 * P.registers + 8) + 11 ≤ _
  unfold printedSpan
  omega

/-- The serial evaluation of any nonempty represented NOR program: `scans`
tape transitions, including every operand and destination address search,
NOR write, instruction advance, output search and report; `acts` literal
local commands compile them; one more command completes. The count is the
cubic CR0.8 bill, not one act per gate. -/
theorem program_count (P : Program) (mem : Memory) (hcode : 0 < P.code.length) :
    ∃ scans acts bit,
      scans ≤ 99 * (P.code.length + 2) * (P.description.span + 1) ^ 3 ∧
      5 * scans ≤ acts ∧ acts ≤ 6 * scans ∧
      acts + 2 ≤ operationCap P.code.length P.description.span ∧
      run P.code mem (P.address (P.code.length - 1) 2) = bit ∧
      MachineRun norTable
        (norConfig (P.description.data (some ∘ mem)) none none none 3 .findInstruction) scans
        (norConfig (reportData (P.description.data (some ∘ run P.code mem)) bit)
          none none none 1 .halt) ∧
      LocalRun programTable ((programPaper P mem).apply programStart) acts
        (norConfig (reportData (P.description.data (some ∘ run P.code mem)) bit)
          none none none 1 .halt).pack ∧
      LocalRun programTable ((programPaper P mem).apply programStart) (acts + 1)
        (doneTape (norConfig (reportData (P.description.data (some ∘ run P.code mem)) bit)
          none none none 1 .halt)) := by
  obtain ⟨n, bit, hn, hb, hrun⟩ := P.complete mem hcode
  obtain ⟨m, hml, hmu, hlocal⟩ := compile_run norTable hrun
  have halt := compile_halt norTable
    (norConfig (reportData (P.description.data (some ∘ run P.code mem)) bit)
      none none none 1 .halt) rfl
  have hcap : m + 2 ≤ operationCap P.code.length P.description.span := by
    unfold operationCap
    nlinarith [Nat.zero_le ((P.code.length + 2) * (P.description.span + 1) ^ 3)]
  refine ⟨n, m, bit, hn, hml, hmu, hcap, hb, hrun, ?_, ?_⟩
  · rw [program_initialization]
    exact hlocal
  · rw [program_initialization]
    exact hlocal.append halt

/-- The cap is monotone in the span bound, so the represented count obeys
CR0.8 at CR0.7's printed span; its scan count obeys `100(G+2)(𝖫+1)^3`. -/
theorem cap_at_printed (P : Program) (din dout : ℕ) (hd : 1 ≤ din + dout)
    {scans acts : ℕ}
    (hs : scans ≤ 99 * (P.code.length + 2) * (P.description.span + 1) ^ 3)
    (ha : acts + 2 ≤ operationCap P.code.length P.description.span) :
    scans ≤ 100 * (P.code.length + 2) *
        (printedSpan P.registers P.code.length din dout + 1) ^ 3 ∧
      acts + 2 ≤ operationCap P.code.length
        (printedSpan P.registers P.code.length din dout) := by
  have hL := span_le_printed P din dout hd
  have hp : (P.description.span + 1) ^ 3 ≤
      (printedSpan P.registers P.code.length din dout + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  constructor
  · calc scans ≤ 99 * (P.code.length + 2) * (P.description.span + 1) ^ 3 := hs
      _ ≤ 100 * (P.code.length + 2) *
          (printedSpan P.registers P.code.length din dout + 1) ^ 3 := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hp
  · calc acts + 2 ≤ operationCap P.code.length P.description.span := ha
      _ ≤ _ := by
        unfold operationCap
        have := Nat.mul_le_mul_left (600 * (P.code.length + 2)) hp
        omega

end MindFormal.A799PaperRepertoire
