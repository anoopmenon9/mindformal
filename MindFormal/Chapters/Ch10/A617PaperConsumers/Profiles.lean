import MindFormal.Chapters.Ch10.A595Paper

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Logic A595Paper Logic.L82.Paper

def profileBits (profile : ℕ) : List Bool :=
  (List.range 4).map profile.testBit

theorem profile_bits_length (profile : ℕ) : (profileBits profile).length = 4 := by
  simp [profileBits]

theorem paper_depends_on_four_bits (query p₀ p₁ : ℕ)
    (h : profileBits p₀ = profileBits p₁) :
    programPaper query p₀ = programPaper query p₁ := by
  have hi : initialRegisters query p₀ = initialRegisters query p₁ := by
    simpa only [initialRegisters, profileBits] using
      congrArg (fun bs ↦ [false, true] ++ (List.range 5).map query.testBit ++ bs) h
  have hm : initialMemory query p₀ = initialMemory query p₁ := congrArg listRegisters hi
  simp only [programPaper, hm]

set_option maxRecDepth 10000 in
theorem initial_paper_span (query profile : ℕ) (z : ℤ)
    (hz : z < 0 ∨ (tapeSpan : ℤ) < z) :
    fixedData (initialMemory query profile) z = .blank := by
  rcases hz with hz | hz
  · simp [fixedData, hz]
  · have ht : tapeSpan = 168620 := tape_span_exact
    have hn : ¬ z < 0 := by omega
    have hb : 168604 < z.toNat := by omega
    simp [fixedData, hn, fixedRecipe, show ¬ z.toNat < 3 by omega,
      show z.toNat ≠ 3 by omega, show ¬ z.toNat < 44100 by omega,
      show ¬ z.toNat < 168604 by omega, show z.toNat ≠ 168604 by omega,
      CellRecipe.read]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The common finite event includes actual native commands, the strict-past
paper fold, and the final recognition coordinate. It is constructed, not data. -/
def NativeProfileBattery
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ (99 / 100 : ℝ) ≤ ground.μ.real good ∧
    ∀ ω ∈ good, ∀ c : Case,
      ProgramTrace ((queryExperiment ground complete v c.1 c.2).supportHistory ω) c.1 c.2 ∧
      (answerRead ((queryExperiment ground complete v c.1 c.2).supportHistory ω) ↔
        intended c = true) ∧
      nativeAnswer ground complete v c.1 c.2 ω = intended c

theorem native_profile_battery
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) :
    NativeProfileBattery ground complete v := by
  obtain ⟨good, hm, hp, hg⟩ := native_battery_event ground complete v
  refine ⟨good, hm, hp, fun ω hω c ↦ ?_⟩
  have h := hg ω hω c
  have he : evaluate c.1 c.2 = intended c := program_truth_table c.1 c.2
  exact ⟨h, h.2.2.trans (by rw [he]),
    (trace_answer ground complete v c.1 c.2 ω h).trans he⟩

/-- 06.25.2. P: the fixed literal 197-gate paper program, the finite Brownian
ground and any common prepared vector values. H: completion of that ground.
C: every trial has the identical mind and neural start; its initial paper
depends on the profile only through four Boolean data, all four are essential,
and the sixteen native majority profiles and common .99 event are realized.
Program, sensory code, positive original noise and alpha .2 decoder are fixed
definitions independent of these data. Both writers and both native timed
records continue on each trial, without resets between operations. This is
the finite prepared example, not a universal or acquired interpreter. -/
@[clause "06.25" 2]
theorem result_06_25_2_L622
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) :
    (∀ query profile,
      (queryExperiment ground complete v query profile).mind = paperMind PaperGlyph ∧
      (queryExperiment ground complete v query profile).start =
        ⟨fun _ ↦ preparedStart (viewCount PaperGlyph) v, measurable_const⟩) ∧
    (∀ profile, (profileBits profile).length = 4) ∧
    (∀ query p₀ p₁, profileBits p₀ = profileBits p₁ →
      programPaper query p₀ = programPaper query p₁) ∧
    (evaluate 3 1 ≠ evaluate 3 0 ∧ evaluate 8 2 ≠ evaluate 8 0 ∧
      evaluate 6 4 ≠ evaluate 6 0 ∧ evaluate 0 8 ≠ evaluate 0 0) ∧
    (∀ profile : Fin 16,
      binaryProfile (majorityWord ground complete v profile) = profile.val) ∧
    NativeProfileBattery ground complete v := by
  exact ⟨fun _ _ ↦ ⟨rfl, rfl⟩, profile_bits_length, paper_depends_on_four_bits,
    runtime_bits_essential, sixteen_native_profiles ground complete v,
    native_profile_battery ground complete v⟩

/-- 06.25.3. P: the single encoded register program and its common prepared
native mind, on any complete original finite Brownian ground. H: only ordinary
ground completion. C: operand/destination searches, every NOR write, instruction
advance, final search and report compile to the fixed local command table;
on one constructed event of mass at least .99 all 512 actual native executions
follow those commands and the actual returned-history paper fold, with the
correct final answer/awareness read. ProgramTrace uses the complete native V
record, including retained releases; IV and the entire physical state continue.
No successful stream, interpreter, gate winner or enclosure is assumed. -/
@[clause "06.25" 3]
theorem result_06_25_3_L622
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) :
    (∀ query profile, ∃ m data, m + 3 ≤ primitiveCap ∧
      LocalRun programTable ((programPaper query profile).apply programStart) m
        (norConfig (reportData data (evaluate query profile)) none none none 1 .halt).pack ∧
      LocalRun programTable ((programPaper query profile).apply programStart) (m + 1)
        (doneTape (norConfig (reportData data (evaluate query profile))
          none none none 1 .halt))) ∧
    NativeProfileBattery ground complete v :=
  ⟨compiled_program, native_profile_battery ground complete v⟩

/-- 06.25.4. P: all 512 rows of the fixed native program and common preparation
on a complete finite Brownian ground. H: ground completion only. C: the literal
197 gates, 208 registers, 168620-square sufficient initial span and
572452304996919083402 primitive/time cap; each native answer has error at most
1/51200, hence majority clearance greater than .49, and the whole native
battery succeeds with mass at least .99 under its actual common coupling.
The last read is at cap minus one and the horizon equals the cap. This is a
conservative finite bound, with bounded fixed sensory strength; no independence
of correctness or reset between operations is inferred. -/
@[clause "06.25" 4]
theorem result_06_25_4_L622
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) :
    program.length = 197 ∧ registers = 208 ∧ tapeSpan = 168620 ∧
    primitiveCap = 572452304996919083402 ∧ reportDeadline + 1 = primitiveCap ∧
    (∀ query profile z, z < 0 ∨ (tapeSpan : ℤ) < z →
      fixedData (initialMemory query profile) z = .blank) ∧
    (49 / 100 : ℝ) < 1 / 2 - 1 / 51200 ∧
    (∀ query profile, ground.μ.real
      {ω | nativeAnswer ground complete v query profile ω ≠ evaluate query profile} ≤
        1 / 51200) ∧ NativeProfileBattery ground complete v := by
  exact ⟨gate_count, rfl, tape_span_exact, primitive_cap_exact, deadline_plus_one,
    initial_paper_span, majority_clearance, native_query_error ground complete v,
    native_profile_battery ground complete v⟩

/-- 06.25.5. P: the fixed recognition-content instrument at the canonical final
report of the actual full native execution, on any complete original finite
Brownian ground and common prepared values. H: completion only. C: a measurable
event of mass at least .99 jointly certifies all 512 returned-paper/native
command histories, their alpha .2 final awareness instrument and Boolean answer.
The instrument reads one actual activity coordinate, never the ideal paper or
its Boolean evaluator. The 480 meaningful word cells have all sixteen native
majority profiles; all coefficients, innovations and IV/V memories are retained.
It asserts this finite prepared family, not unrestricted learned logic. -/
@[clause "06.25" 5]
theorem result_06_25_5_L622
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) :
    (∀ G : PhysicalGlobalData (viewCount PaperGlyph + 4) 2 Unit Unit,
      answerRead G ↔ (1 / 5 : ℝ) ≤ G.x reportDeadline (viewPort (doneView true))) ∧
    NativeProfileBattery ground complete v ∧
    (∀ profile : Fin 16,
      binaryProfile (majorityWord ground complete v profile) = profile.val) :=
  ⟨fun _ ↦ Iff.rfl, native_profile_battery ground complete v,
    sixteen_native_profiles ground complete v⟩

end
end MindFormal.A617PaperConsumers
