import MindFormal.Chapters.Ch16.A695LogicPaper.DrawGeneralIteration
import MindFormal.Chapters.Ch16.A695LogicPaper.SecurityImplementation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.GeneralSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
local instance generalSecurityImplementationLocal1 : DecidableEq Symbol := Classical.decEq Symbol

variable {m n : ℕ} (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q digits attempts : ℕ)
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs)
  (E : StateExperiment Ω (viewCount Symbol+4) 2 Unit Unit (PageFamily.Coord (viewCount Symbol+4)))

local notation "s" => initialTape estimate Q digits attempts
local notation "H" => deadline estimate Q digits attempts
local notation "start" => Command.write 1 (Tape.view (initialTape estimate Q digits attempts) 1)

def plannedAcceptance (ω : Ω) : Option ℕ := SecurityProgram.firstAccepted Q
  (SecurityProgram.blocksEquiv digits attempts
    (scanBits estimate Q digits attempts (fun k ↦ idealBit P σs E k ω)))

def nativeWord (ω : Ω) (i : Fin 3) : ℕ :=
  readWords (width estimate Q digits attempts) (compiled estimate Q digits attempts).placement.words
    (GenericPaper.readMemory (physicalProgram estimate Q digits attempts).description
      (receivedPaper E s (drawDecode bitGlyph start RandomInput.table) ω H))
    ((assembly m n Q attempts).result i)

def outputAgrees (ω : Ω) : Prop :=
  let accepted := plannedAcceptance estimate Q digits attempts P σs E ω
  ∀ i,nativeWord estimate Q digits attempts E ω i=
    ![sampleState accepted 0,sampleState accepted 1,
      (SecurityProgram.selectCount (SecurityProgram.optimize estimate Q) (accepted.getD 0)).val] i

/-- Literal output correctness on an arbitrary native run at its actual
prepared paper instrument; the ready event is discharged in the next theorem. -/
theorem output_of_ready (hQ : 0<Q) (ω : Ω)
    (hr : generalProgramReady P σs E s drawView bitGlyph start RandomInput.table H ω) :
    outputAgrees estimate Q digits attempts P σs E ω := by
  dsimp only [outputAgrees]
  intro i
  unfold nativeWord
  have he : receivedPaper E s (drawDecode bitGlyph start RandomInput.table) ω H=
      idealTape s drawView bitGlyph start RandomInput.table (fun k ↦ idealBit P σs E k ω) H :=
    hr.2.2
  rw [he,← execute_ideal]
  exact physical_output estimate Q digits attempts hQ (fun k ↦ idealBit P σs E k ω) i

include hs in
/-- Complete primitive work, output and failed exits are charged without
restricting E to the constructed existential family. Only the raw implementation
and initial preparation certificates and finite horizon are supplied. -/
theorem native_output_error
    (C : ProgramCoefficients P σs E s drawView bitGlyph start RandomInput.table)
    (hzero : ∀ᵐ ω ∂E.ground.μ,
      generalProgramReady P σs E s drawView bitGlyph start RandomInput.table 0 ω)
    (hH : (H : ℝ≥0)≤E.horizon) (hQ : 0<Q) {B : Set Ω}
    (hB : MeasurableSet[E.ground.filtration 0] B) :
    E.ground.μ.real (B ∩ {ω | ¬outputAgrees estimate Q digits attempts P σs E ω})≤
      min 1 ((H : ℝ)*ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
        (attempts*digits : ℕ)*couplingPrice (viewCount Symbol) P σs)*E.ground.μ.real B := by
  let := E.ground.probability
  have hd := physical_draw_cap estimate Q digits attempts hQ
  have hn := general_program_native_coupling P σs hs E s drawView bitGlyph
    start RandomInput.table C hzero H H (attempts*digits) hH
      (fun _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
      (by
        intro u
        convert hd u using 1
        congr 1
        ext k
        simp only [Finset.mem_filter]) hB
  apply le_trans (measureReal_mono (μ := E.ground.μ) ?_) hn
  rintro ω ⟨hω,hbad⟩
  refine ⟨hω,?_⟩
  by_contra hn
  have hr : generalProgramReady P σs E s drawView bitGlyph start RandomInput.table H ω := by
    by_contra hr
    exact hn (Or.inl ⟨H,le_rfl,hr⟩)
  exact hbad (output_of_ready estimate Q digits attempts P σs E hQ ω hr)

include hs in
/-- The sampler's attempted words use the experiment's original private
activity increments. No actual successful exit or external integer is assumed. -/
theorem native_sampler_law (hQ : 1<Q)
    (information : {info : MeasurableSpace Ω // info ≤ (letI := mΩ; E.ground.filtration 0)})
    {B : Set Ω} (hB : MeasurableSet[information.val] B) :
    E.ground.μ.real (B ∩ {ω | plannedAcceptance estimate Q (SecurityProgram.bitCount Q) attempts
      P σs E ω=none})=SecurityProgram.rejectionPrice Q attempts*E.ground.μ.real B ∧
    ∀ x,x<Q → E.ground.μ.real (B ∩ {ω | plannedAcceptance estimate Q
      (SecurityProgram.bitCount Q) attempts P σs E ω=some x})=
        ((1-SecurityProgram.rejectionPrice Q attempts)/(Q : ℝ))*E.ground.μ.real B := by
  have h := paper_sampler_probabilities P hs E
    (PrivateSecurity.inputTime estimate Q (SecurityProgram.bitCount Q) attempts)
    (PrivateSecurity.inputTime_next estimate Q (SecurityProgram.bitCount Q) attempts)
    information hB Q attempts hQ
  exact h

end
end MindFormal.A695LogicPaper.GeneralSecurity
