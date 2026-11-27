import MindFormal.Chapters.Ch16.A695LogicPaper.PaperPaymentExperiment
import MindFormal.Run.A695LogicPaper.PaymentPrefix

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic GenericPaper
open IntegerProgram
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
local instance paperPaidExecutionLocal1 : DecidableEq Symbol := Classical.decEq Symbol

variable {Ω : Type*} [MeasurableSpace Ω]

def committedPaper {Γ J T Λ : Type*} [Fintype J] [Fintype T] [Fintype Λ] {N n : ℕ}
    (E : StateExperiment Ω N n T Λ J) (initial : Tape Γ) (decode : Fin N → Command Γ)
    (ω : Ω) : Tape Γ := historyState initial decode
  (actionPast E.horizon (nativeActionHistory ((E.supportHistory ω).native E.horizon false)))

theorem committed_read_measurable {Γ J T Λ Y : Type*}
    [Fintype J] [Fintype T] [Fintype Λ] [MeasurableSpace Y] {N n : ℕ}
    (E : StateExperiment Ω N n T Λ J) (initial : Tape Γ) (decode : Fin N → Command Γ)
    (read : Tape Γ → Y) : Measurable (fun ω ↦ read (committedPaper E initial decode ω)) :=
  (history_read_measurable initial decode read).comp
    (actionPast_measurable.comp (measurable_const.prodMk
      (actual_history_measurable E E.horizon false)))

variable (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (E : StateExperiment Ω (viewCount Symbol+4) 2 Unit Unit (PageFamily.Coord (viewCount Symbol+4)))
  (F : Execution)
local notation "start" => Command.write 1 (F.initial.view 1)
local notation "decode" => drawDecode bitGlyph start RandomInput.table

def committedInteger (ω : Ω) (r : ℕ) : ℕ :=
  readWords F.arithmetic.width F.arithmetic.compiled.placement.words
    (readMemory F.arithmetic.program.description (committedPaper E F.initial decode ω)) r

def committedAgreement (ω : Ω) : Prop :=
  ∀ r,committedInteger E F ω r=evaluate F.arithmetic.commands F.arithmetic.input r

theorem committed_agreement_measurable : MeasurableSet {ω | committedAgreement E F ω} := by
  simp only [committedAgreement,ofPred_forall]
  apply MeasurableSet.iInter
  intro r
  exact measurableSet_eq_fun (committed_read_measurable E F.initial decode
    (fun s ↦ readWords F.arithmetic.width F.arithmetic.compiled.placement.words
      (readMemory F.arithmetic.program.description s) r)) measurable_const

/-- Read the actual literal submission at the scoring deadline. The last
computed native act occurs strictly before it, with its refractory period
protecting the committed record. The deadline never advances a late program. -/
theorem committed_output_of_ready
    (C : ProgramCoefficients P σs E F.initial drawView bitGlyph start RandomInput.table)
    (hwindow : (F.count : ℝ)<E.horizon ∧ (E.horizon : ℝ) ≤ F.count+1)
    (ω : Ω) (hr : generalProgramReady P σs E F.initial drawView bitGlyph start
      RandomInput.table F.count ω) : committedAgreement E F ω := by
  have htime : (E.horizon : ℝ) ≤ (F.count : ℝ)+(E.supportHistory ω).pause false := by
    rw [C.pause ω]
    exact hwindow.2
  have hpast:=native_past_after ((E.supportHistory ω).native E.horizon false) F.count
    (idealLabel F.initial drawView bitGlyph start RandomInput.table
      (fun k ↦ idealBit P σs E k ω) F.count) hr.2.1 hwindow.1 htime
  have hp : committedPaper E F.initial decode ω=idealTape F.initial drawView bitGlyph
      start RandomInput.table (fun k ↦ idealBit P σs E k ω) F.count := by
    unfold committedPaper
    rw [hpast]
    exact hr.2.2
  intro r
  unfold committedInteger
  rw [hp,← execute_ideal]
  exact F.output _ r

include hs in
/-- Conditional full native error at the actual scoring instrument. Every
input copy, arithmetic instruction, scan, report, diagnostic and Done step is
charged; this remains the original complete-ground conditional bound. -/
theorem committed_native_error
    (C : ProgramCoefficients P σs E F.initial drawView bitGlyph start RandomInput.table)
    (hzero : ∀ᵐ ω ∂E.ground.μ,generalProgramReady P σs E F.initial drawView bitGlyph
      start RandomInput.table 0 ω)
    (hwindow : (F.count : ℝ)<E.horizon ∧ (E.horizon : ℝ) ≤ F.count+1)
    {B : Set Ω} (hB : MeasurableSet[E.ground.filtration 0] B) :
    E.ground.μ.real (B ∩ {ω | ¬committedAgreement E F ω}) ≤
      min 1 ((F.count : ℝ)*(ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
        couplingPrice (viewCount Symbol) P σs))*E.ground.μ.real B := by
  let := E.ground.probability
  have hH : (F.count : ℝ≥0) ≤ E.horizon := by exact_mod_cast hwindow.1.le
  have hn:=general_program_native_coupling P σs hs E F.initial drawView bitGlyph start
    RandomInput.table C hzero F.count F.count F.count hH
    (fun _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    (fun _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)) hB
  rw [← mul_add] at hn
  apply le_trans (measureReal_mono (μ:=E.ground.μ) ?_) hn
  rintro ω ⟨hω,hbad⟩
  refine ⟨hω,?_⟩
  by_contra hn
  apply hbad
  apply committed_output_of_ready P σs E F C hwindow ω
  by_contra hr
  exact hn (Or.inl ⟨F.count,le_rfl,hr⟩)

end
end MindFormal.A695LogicPaper.PaperGames
