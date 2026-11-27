import MindFormal.Tools.A695LogicPaper.PaperArithmetic
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawIteration
import MindFormal.Run.A695LogicPaper.PaperMeasurable

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram GenericPaper
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
local instance paperNativeExecutionLocal1 : DecidableEq Symbol:=Classical.decEq Symbol

/-- A finite literal algorithm with its proved pure tape execution.
Native stochastic success is derived below, never a field here. -/
structure Execution where
  arithmetic : Arithmetic
  initial : Tape Symbol
  count : ℕ
  output : ∀ (u : ℕ → Bool) (r : ℕ),
    readWords arithmetic.width arithmetic.compiled.placement.words
      (readMemory arithmetic.program.description (execute u 0 count initial)) r=
        evaluate arithmetic.commands arithmetic.input r

namespace Execution

def ordinary (A : Arithmetic) : Execution where
  arithmetic:=A
  initial:=A.tape
  count:=A.deadline
  output:=A.physical_output

end Execution

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values) (F : Execution)

def arithmeticExperiment := drawExperiment P σs hs ground complete F.count v
  F.initial drawView bitGlyph (.write 1 (F.initial.view 1)) RandomInput.table

local notation "E" => arithmeticExperiment P σs hs ground complete v F
local notation "start" => Command.write 1 (F.initial.view 1)

def nativeInteger (ω : Ω) (r : ℕ) : ℕ :=
  readWords F.arithmetic.width F.arithmetic.compiled.placement.words
    (readMemory F.arithmetic.program.description
      (receivedPaper (E) F.initial (drawDecode bitGlyph start RandomInput.table) ω F.count)) r

def arithmeticAgreement (ω : Ω) : Prop :=
  ∀ r,nativeInteger P σs hs ground complete v F ω r=
    evaluate F.arithmetic.commands F.arithmetic.input r

theorem native_integer_measurable (r : ℕ) :
    Measurable (fun ω ↦ nativeInteger P σs hs ground complete v F ω r) :=
  received_read_measurable (E) F.initial (drawDecode bitGlyph start RandomInput.table)
    (fun s ↦ readWords F.arithmetic.width F.arithmetic.compiled.placement.words
      (readMemory F.arithmetic.program.description s) r) F.count

theorem arithmetic_agreement_measurable :
    MeasurableSet {ω | arithmeticAgreement P σs hs ground complete v F ω} := by
  simp only [arithmeticAgreement,ofPred_forall]
  apply MeasurableSet.iInter
  intro r
  exact measurableSet_eq_fun
    (native_integer_measurable P σs hs ground complete v F r) measurable_const

/-- All integer records, including every intermediate forecast, are the
literal words written by native V labels. No successful stream is supplied. -/
theorem arithmetic_output_of_ready (ω : Ω)
    (hr : programReady P σs hs ground complete F.count v F.initial drawView bitGlyph
      start RandomInput.table F.count ω) :
    arithmeticAgreement P σs hs ground complete v F ω := by
  intro r
  unfold nativeInteger
  have he : receivedPaper (E) F.initial (drawDecode bitGlyph start RandomInput.table)
      ω F.count=idealTape F.initial drawView bitGlyph start RandomInput.table
        (fun k ↦ idealBit P σs (E) k ω) F.count:=hr.2.2
  rw [he,← execute_ideal]
  exact F.output _ r

/-- Every input copy, scan, arithmetic command, report and padded completion
is charged at its actual interpreter count. The conditional bound includes
failed native records, and uses no independence of participant successes. -/
theorem arithmetic_native_error {B : Set Ω}
    (hB : MeasurableSet[ground.filtration 0] B) :
    ground.μ.real (B ∩ {ω | ¬arithmeticAgreement P σs hs ground complete v F ω}) ≤
      min 1 ((F.count : ℝ)*(ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
        couplingPrice (viewCount Symbol) P σs))*
        ground.μ.real B := by
  let := ground.probability
  have hn := program_native_coupling P σs hs ground complete F.count v F.initial
    drawView bitGlyph start RandomInput.table F.count F.count F.count le_rfl
    (fun _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    (fun _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)) hB
  rw [← mul_add] at hn
  apply le_trans (measureReal_mono (μ:=ground.μ) ?_) hn
  rintro ω ⟨hω,hbad⟩
  refine ⟨hω,?_⟩
  by_contra hn
  apply hbad
  apply arithmetic_output_of_ready P σs hs ground complete v F ω
  by_contra hr
  exact hn (Or.inl ⟨F.count,le_rfl,hr⟩)

end
end MindFormal.A695LogicPaper.PaperGames
