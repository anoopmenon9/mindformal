import MindFormal.Chapters.Ch11.A630PaperPrograms.Operations
import MindFormal.Chapters.Ch11.A630PaperPrograms.BooleanBill
import MindFormal.Tools.A630PaperPrograms.BooleanEnumeration

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open Set MeasureTheory A595Paper
open scoped NNReal BigOperators

def paperReport (view : View ProgramGlyph) : Option Bool :=
  match (view 1).1.atom with
  | .bit bit => some bit
  | _ => none

@[simp] theorem paperReport_done (bit : Bool) : paperReport (doneView bit) = some bit := by
  simp [paperReport, doneView]

/-- Correctness under complete operation and answer certificates, on any
admitted mind. The answer certificate reads the actual report cell, not
the desired semantic verdict. All other work cells are retained. -/
def CompleteTest (test : Test) : Prop :=
  ∀ {N n : ℕ} {T Λ : Type} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (decode : Fin N → Command ProgramGlyph)
    (enter exit : MindState (Fin N) n T Λ →
      FiniteActionHistory (Fin N) → FiniteActionHistory (Fin N) → Prop),
    (∀ k ≤ reportDeadline test, OperationCertificate G H (programPaper test) decode
      programStart programTable enter exit k) →
    let actual := nativePaper G H (programPaper test) decode (reportDeadline test + 1)
    actual.view = doneView (evaluate test) ∧
    (∀ r < registerCount test,
      (actual.cells ((layout test).reg r + r + 1)).1.atom =
        registerAtom ((finalRegisters test)[r]?)) ∧
    (∀ answer : Bool, some answer = paperReport actual.view →
      answer = decide (entails test))

theorem complete_test (test : Test) : CompleteTest test := by
  intro N n T Λ _ _ G H decode enter exit cert
  have hp := certified_paper G H (programPaper test) decode programStart programTable
    enter exit (reportDeadline test) cert
  have hd : (controlledTape (programPaper test) programStart programTable
      (reportDeadline test)).view = doneView (evaluate test) := by
    rw [controlled_program_done test _ (by unfold reportDeadline; omega), canonical_done_view]
  refine ⟨by exact congrArg Tape.view hp |>.trans hd, ?_, ?_⟩
  · intro r hr
    rw [hp]
    exact final_bank test r hr
  · intro answer ha
    rw [hp, hd, paperReport_done] at ha
    have he := Option.some.inj ha
    have hv : evaluate test = decide (entails test) := by cases test <;> decide +kernel
    exact he.trans hv

def NativeRecords {atoms : ℕ} (f : BooleanEnumeration.Formula atoms) : Prop :=
  ∃ p : Nat.Partrec.Code, ∀ count,
    p.eval count = Part.some (Encodable.encode (BooleanEnumeration.records f count)) ∧
    UniversalResult p count (Encodable.encode (BooleanEnumeration.records f count))

theorem native_records {atoms : ℕ} (f : BooleanEnumeration.Formula atoms) : NativeRecords f := by
  obtain ⟨p, hp⟩ := BooleanEnumeration.records_code f
  refine ⟨p, fun count ↦ ⟨hp count, ?_⟩⟩
  apply universal_result
  rw [hp count]
  exact Part.mem_some _

/-- 25.13.1. P: finite interpreted syntax, declared atom meanings, literal
counter/evaluator programs and paper. H: the source's complete native
operation/answer certificates on an arbitrary admitted mind. C: the mind's
own outputs generate all assignments, check flags and retain every record;
every finite formula also has a terminating encoded record program on the
one fixed universal interpreter. The prepared original-ground witness is
constructed separately below, rather than substituted for the universal
conditional claim. No enumeration or verdict is an input stream. -/
@[clause "25.13" 1]
theorem result_25_13_1_L635 :
    (∀ test, computedValuations test =
      [(false, false), (false, true), (true, false), (true, true)] ∧
      computedFlags test = (computedValuations test).map (fun a ↦ flag test a.1 a.2) ∧
      CompleteTest test) ∧
    (∀ atoms (f : BooleanEnumeration.Formula atoms),
      NativeRecords f ∧
      (BooleanEnumeration.records f (2 ^ atoms)).map Prod.fst = List.range (2 ^ atoms) ∧
      ((∀ v, BooleanEnumeration.meaning f v = false) ↔
        ∀ value bit, (value, bit) ∈ BooleanEnumeration.records f (2 ^ atoms) → bit = false)) := by
  refine ⟨fun test ↦ ⟨native_counter_data test, counter_matches_meaning test, complete_test test⟩,
    fun atoms f ↦ ⟨native_records f, BooleanEnumeration.counter_values f _,
      BooleanEnumeration.exact_flags f⟩⟩

/-- 25.13.2. P/H: the full unpruned MP, MT and positive-consequent control
programs, with complete native operation/answer certificates. C: MP and MT
are established, the control's actual 11 counterexample is retained, and
the canonical native report gives that verdict on every such admitted
mind. The second conjunct constructs the prepared all-moving noisy
implementation and its actual awareness/answer error bill, without
assuming its winners or enclosure. -/
@[clause "25.13" 2]
theorem result_25_13_2_L635 {Ω : Type*} [MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values) :
    (entails .mp ∧ entails .mt ∧ ¬ entails .control ∧
      flag .control true true = true ∧ ∀ test, CompleteTest test) ∧
    (∀ test, ground.μ.real {ω | nativeAnswer ground complete v test ω ≠ decide (entails test)} ≤
      (reportDeadline test : ℝ) / (51200 * Logic.L82.Paper.primitiveCap)) := by
  exact ⟨⟨meaning_table.1, meaning_table.2.1, meaning_table.2.2, rfl, complete_test⟩,
    (prepared_boolean_programs ground complete v).2.2.2.2⟩

/-- The complete error bill on the represented finite program, for
arbitrary admitted operation/physical/entry certificates. A physical
operation includes its actual entering and exiting state and paper effect.
Any answer-certificate failure belongs in the last primitive's event. -/
def BooleanBill (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
    (entry : Set Ω) (native paper : ℕ → Set Ω),
    MeasurableSet entry → (∀ j, MeasurableSet (native j)) →
    (∀ j, MeasurableSet (paper j)) →
    ∀ ε₀ : ℝ, ε₀ ∈ Icc (0 : ℝ) 1 → 1 - ε₀ ≤ μ.real entry →
    ∀ p : ℕ → ℝ, (∀ j, p j ∈ Icc (0 : ℝ) 1) →
    (∀ j, 0 < μ.real (completePrefix entry (fun k ↦ native k ∩ paper k) j) →
      actualError μ entry (fun k ↦ native k ∩ paper k) j ≤ p j) →
    ∀ test : Test,
      μ.real (completePrefix entry (fun k ↦ native k ∩ paper k) (primitiveCap test))ᶜ ≤
        1 - (1 - ε₀) * (∏ j ∈ Finset.range (primitiveCap test), (1 - p j)) ∧
      1 - (1 - ε₀) * (∏ j ∈ Finset.range (primitiveCap test), (1 - p j)) ≤
        min 1 (ε₀ + ∑ j ∈ Finset.range (primitiveCap test), p j)

/-- 25.13.3, CR11.3. P: the exact unpruned generation/check/report
programs, unary register layout and all counted native primitives.
C: all four printed resource columns; complete conditional bills include
physical paper, preparation and any actual learned entry on an arbitrary
admitted mind. H: those complete reachable conditional certificates, as
printed, rather than independent gate errors. Separately, for every
positive finite-battery tolerance, one positive amplitude is selected
once and the admitted all-moving prepared mind constructs a native event
for all three tests. All future larger jobs retain that member's actual
allowance; this is not unlimited accuracy for an already fixed mind. -/
@[clause "25.13" 3]
theorem result_25_13_3_L635 {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε) :
    BooleanBill Ω ∧
    ((gateCount .mp, registerCount .mp, tapeSpan .mp, primitiveCap .mp) =
      (65, 67, 18353, 248552556919732802) ∧
    (gateCount .mt, registerCount .mt, tapeSpan .mt, primitiveCap .mt) =
      (73, 75, 22945, 543667637094120002) ∧
    (gateCount .control, registerCount .control, tapeSpan .control, primitiveCap .control) =
      (69, 71, 20585, 371642612576385602)) ∧
    ∃ σ : ℝ, ∃ hσ : 0 < σ,
      ∀ (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
        (complete : CompletedEquationGround ground)
        (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values),
      ∃ good : Set Ω, MeasurableSet good ∧ 1 - ε ≤ ground.μ.real good ∧
        ∀ ω ∈ good, ∀ test,
          NativeTest test
            ((NoiseChoice.paperExperiment σ hσ ground complete (primitiveCap test) v
              (programPaper test) programStart programTable).supportHistory ω) := by
  refine ⟨?_, finite_boolean_battery ε hε⟩
  intro μ _ entry native paper he hn hw ε₀ hε₀ hentry p hp cert test
  exact result_25_12_3_L635 μ entry native paper he hn hw ε₀ hε₀ hentry p hp cert
    (primitiveCap test)

end
end MindFormal.A630PaperPrograms
